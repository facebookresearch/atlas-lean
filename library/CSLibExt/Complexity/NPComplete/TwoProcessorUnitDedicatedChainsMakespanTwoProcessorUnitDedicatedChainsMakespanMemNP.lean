/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two-processor unit dedicated chain scheduling belongs to NP

* `twoProcessorUnitDedicatedChainsMakespan_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

-- The certificate lists start times in job order. Strict increase along every arc
-- certifies acyclicity, so the verifier need not compute the transitive closure.
private def verify (z : TwoProcessorUnitDedicatedChainsInstance × List ℕ) : Bool :=
  let m := z.1.1.1
  let fixs := z.1.1.2.1
  let bound := z.1.1.2.2
  let arcs := z.1.2
  let times := z.2
  decide (m = 2 ∧ 0 < bound ∧
    (∀ ps ∈ fixs, ps ≠ [] ∧ ps.dedup = ps ∧ ∀ p ∈ ps, p < m) ∧
    arcs.dedup = arcs ∧ (∀ a ∈ arcs, a.1 < fixs.length ∧ a.2 < fixs.length) ∧
    (∀ a ∈ arcs, ∀ b ∈ arcs, a.1 = b.1 → a = b) ∧
    (∀ a ∈ arcs, ∀ b ∈ arcs, a.2 = b.2 → a = b) ∧
    times.length = fixs.length ∧ (∀ t ∈ times, t < bound) ∧
    (∀ a ∈ arcs, times.getD a.1 0 < times.getD a.2 0) ∧
    ∀ j ∈ List.range fixs.length, ∀ k ∈ List.range fixs.length, j ≠ k →
      (∃ p ∈ fixs.getD j [], p ∈ fixs.getD k []) → times.getD j 0 ≠ times.getD k 0)

private theorem polyVerify : PolyRaw verify := by
  have imp (p q : Prop) [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold verify
  simp only [Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem, imp, ne_eq,
    decide_not]
  fun_prop

private theorem certificate_sound (i : TwoProcessorUnitDedicatedChainsInstance) (times : List ℕ)
    (h : verify (i, times) = true) :
    WellFormed i ∧ TwoProcessorUnitDedicatedChainsMakespanFeasible i := by
  simp only [verify, decide_eq_true_eq, List.dedup_eq_self, List.mem_range] at h
  obtain ⟨hm, hpos, hp, hn, he, hsucc, hpred, hl, hb, hprec, hshare⟩ := h
  let t (j : ℕ) := times.getD j 0
  refine ⟨⟨⟨by omega, hp, hpos⟩, hm, hn, he, hsucc, hpred, ?_⟩,
    fun j => t j, ⟨?_, fun j k hjk => hprec _ hjk⟩, ?_⟩
  · intro j hcycle
    have hlt : Relation.TransGen (· < ·) (t j) (t j) :=
      hcycle.lift t (fun a b hab => hprec (a, b) hab)
    rw [Relation.transGen_eq_self] at hlt
    exact lt_irrefl _ hlt
  · intro j k hjk hcommon
    have hne : t j ≠ t k := hshare j j.isLt k k.isLt (fun e => hjk (Fin.ext e)) (by
      rwa [List.getD_eq_get _ _ j, List.getD_eq_get _ _ k])
    exact lt_or_gt_of_ne hne
  · intro j
    have hj : j.val < times.length := hl.symm ▸ j.isLt
    apply hb (times.getD j 0)
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj

private theorem certificate_complete {i : TwoProcessorUnitDedicatedChainsInstance}
    (hw : WellFormed i) {s : Fin i.1.2.1.length → ℕ} (hs : IsSchedule i s)
    (hb : ∀ j, s j + 1 ≤ i.1.2.2) : verify (i, List.ofFn s) = true := by
  obtain ⟨⟨-, hp, hpos⟩, hm, hn, he, hsucc, hpred, -⟩ := hw
  have ht (j : ℕ) (hj : j < i.1.2.1.length) : (List.ofFn s).getD j 0 = s ⟨j, hj⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
  simp only [verify, decide_eq_true_eq, List.dedup_eq_self, List.mem_range]
  refine ⟨hm, hpos, hp, hn, he, hsucc, hpred, List.length_ofFn, ?_, ?_, ?_⟩
  · intro t ht'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht'
    exact hb j
  · intro a ha
    obtain ⟨hj, hk⟩ := he a ha
    rw [ht _ hj, ht _ hk]
    exact hs.2 ⟨_, hj⟩ ⟨_, hk⟩ ha
  · intro j hj k hk hjk hcommon
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hcommon
    rw [ht _ hj, ht _ hk]
    have h := hs.1 ⟨j, hj⟩ ⟨k, hk⟩ (fun e => hjk (congrArg Fin.val e)) hcommon
    omega

open PolyRaw in
private theorem length_certificate {i : TwoProcessorUnitDedicatedChainsInstance}
    {s : Fin i.1.2.1.length → ℕ} (hb : ∀ j, s j + 1 ≤ i.1.2.2) :
    (bitEncode (List.ofFn s)).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hrest := (length_encode_snd_le i.1).trans (length_encode_fst_le i)
  have hlen := (length_le_encode_list i.1.2.1).trans ((length_encode_fst_le i.1.2).trans hrest)
  refine (length_encode_list_le _ (bitEncode i).length ?_).trans ?_
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (length_encode_nat_mono (Nat.le_of_succ_le (hb j))).trans
      ((length_encode_snd_le i.1.2).trans hrest)
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ hlen

end Helpers

/-- **DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitDedicatedChainsMakespan_mem_NP :
    twoProcessorUnitDedicatedChainsMakespanDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hci : PolyCanonical TwoProcessorUnitDedicatedChainsInstance :=
    polyCanonical_prod (polyCanonical_prod hc
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list hc)) hc))
      (polyCanonical_list (polyCanonical_prod hc hc))
  have hdi : PolyDecodable TwoProcessorUnitDedicatedChainsInstance :=
    polyDecodable_prod (polyDecodable_prod hd
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hd)) hd))
      (polyDecodable_list (polyDecodable_prod hd hd))
  refine mem_NP_of_polyRaw hci hdi (polyCanonical_list hc) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ TwoProcessorUnitDedicatedChainsMakespanFeasible i)
    ?_ polyVerify certificate_sound (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) x <;>
      simp [twoProcessorUnitDedicatedChainsMakespanDec, hx]
  · rintro i ⟨hw, s, hs, hb⟩
    exact ⟨List.ofFn s, certificate_complete hw hs hb, by simpa using length_certificate hb⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan
