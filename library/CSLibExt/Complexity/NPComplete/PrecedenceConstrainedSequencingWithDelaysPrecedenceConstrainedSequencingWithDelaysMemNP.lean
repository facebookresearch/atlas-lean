/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelaysDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP

This module proves `precedenceConstrainedSequencingWithDelays_mem_NP`.
The certificate lists binary start times. The verifier checks distinctness, the time bound,
and every precedence edge. Strictly increasing start times also certify acyclicity.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)

private abbrev Inst := PrecedenceConstrainedSequencingWithDelaysInstance

private def scheduleOK (i : PrecedenceConstrainedSequencingWithDelaysInstance)
    (ss : List ℕ) : Prop :=
  ss.length = i.1.length ∧ ss.Nodup ∧
    (∀ t : Task i, ss[t.val]! < i.2.2.2) ∧
    (∀ d ∈ i.1, d ≤ i.2.2.1) ∧
    ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧
      ss[e.1]! + i.1[e.1]! < ss[e.2]!

-- Once the lengths agree, the bound on all tasks is a bounded scan of the certificate.
private theorem startBound_iff {i : Inst} {ss : List ℕ} (hlen : ss.length = i.1.length) :
    (∀ t : Task i, ss[t.val]! < i.2.2.2) ↔ ∀ s ∈ ss, s < i.2.2.2 := by
  simp +contextual [Task, Fin.forall_iff, List.forall_mem_iff_getElem, ← hlen]

private theorem testSchedule : Test fun z : Inst × List ℕ =>
    0 < z.1.2.2.1 ∧ 0 < z.1.2.2.2 ∧ scheduleOK z.1 z.2 := by
  have z := Readable.input (Γ := Inst × List ℕ)
  have delays := z.fst.fst
  have edges := z.fst.snd.fst
  have D := z.fst.snd.snd.fst
  have K := z.fst.snd.snd.snd
  have ss := z.snd
  have distinct : Test fun z : Inst × List ℕ => z.2.Nodup := by
    obtain ⟨_, hp, h⟩ := ss
    refine ⟨_, ListChecks.polyDistinctBy (f := Computability.decodeNat)
      (polyNatEq polyFirstFrame polyAfterFrame) hp, fun s x hs => ?_⟩
    obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.mp ((decode_list_nat _).symm.trans (h s x hs))
    rw [ListChecks.distinctBy_iff _ hps, he]
  have starts : Test fun z : Inst × List ℕ => ∀ s ∈ z.2, s < z.1.2.2.2 :=
    Test.all ss (Test.lt Readable.input.snd K.lift)
  have lags : Test fun z : Inst × List ℕ => ∀ d ∈ z.1.1, d ≤ z.1.2.2.1 :=
    Test.all delays (Test.le Readable.input.snd D.lift)
  have e : Readable (fun p : (Inst × List ℕ) × ℕ × ℕ => p.2) := Readable.input.snd
  have precedence : Test fun z : Inst × List ℕ => ∀ a ∈ z.1.2.1,
      a.1 < z.1.1.length ∧ a.2 < z.1.1.length ∧ z.2[a.1]! + z.1.1[a.1]! < z.2[a.2]! := by
    refine Test.all edges ((Test.lt e.fst delays.len.lift).and
      ((Test.lt e.snd delays.len.lift).and ?_))
    simp only [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    exact Test.lt ((ss.lift.get e.fst default).add (delays.lift.get e.fst default))
      (ss.lift.get e.snd default)
  refine (Test.lt (.const 0) D).and ((Test.lt (.const 0) K).and ?_)
  convert (Test.eq ss.len delays.len).and (distinct.and (starts.and (lags.and precedence))) using 1
  funext p
  exact propext (and_congr_right fun hlen => and_congr_right' (and_congr_left'
    (startBound_iff (i := p.1) hlen)))

private theorem scheduleOK_iff (i : PrecedenceConstrainedSequencingWithDelaysInstance) :
    (∃ ss, scheduleOK i ss) ↔
      (∀ d ∈ i.1, d ≤ i.2.2.1) ∧
      (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length) ∧
      PrecedenceConstrainedSequencingWithDelaysFeasible i := by
  constructor
  · rintro ⟨ss, hlen, hn, hb, hd, he⟩
    refine ⟨hd, fun e hm => ⟨(he e hm).1, (he e hm).2.1⟩,
      fun t => ss[t.val]!, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro a b hab
      apply Fin.ext
      have ha : a.val < ss.length := by omega
      have hb : b.val < ss.length := by omega
      exact (hn.getElem_inj_iff (hi := ha) (hj := hb)).mp (by
        simpa [getElem!_pos, ha, hb] using hab)
    · intro a b hab
      change ss[b.val]! < ss[a.val]! at hab
      change ss[b.val]! + 1 ≤ ss[a.val]!
      omega
    · intro a b hab
      have := (he (a.val, b.val) hab).2.2
      simpa [delay, List.get_eq_getElem, getElem!_pos, a.isLt] using this
    · intro t
      change ss[t.val]! + 1 ≤ i.2.2.2
      have := hb t
      omega
  · rintro ⟨hd, he, σ, hσ, hlag, hb⟩
    refine ⟨List.ofFn σ, by simp, ?_, ?_, hd, ?_⟩
    · exact List.nodup_ofFn.mpr hσ.1
    · intro t
      simpa using hb t
    · intro e hm
      have ha := (he e hm).1
      have hb' := (he e hm).2
      refine ⟨ha, hb', ?_⟩
      have := hlag ⟨e.1, ha⟩ ⟨e.2, hb'⟩ hm
      simpa [delay, List.get_eq_getElem, getElem!_pos, ha, hb'] using this

private theorem feasible_acyclic {i : PrecedenceConstrainedSequencingWithDelaysInstance}
    (h : PrecedenceConstrainedSequencingWithDelaysFeasible i) :
    ∀ t : Task i, ¬ Relation.TransGen (Edge i) t t := by
  obtain ⟨σ, _, he, _⟩ := h
  have hlt {a b : Task i} (hab : Relation.TransGen (Edge i) a b) : σ a < σ b := by
    induction hab with
    | single hab => have := he _ _ hab; omega
    | tail _ hab ih => have := he _ _ hab; omega
  intro t ht
  exact Nat.lt_irrefl _ (hlt ht)

private theorem certificate {x : List Bool} {i : Inst} (hi : bitDecode x = some i)
    (hw : WellFormed i) (hf : PrecedenceConstrainedSequencingWithDelaysFeasible i) :
    ∃ ss, scheduleOK i ss ∧ (bitEncode ss).length ≤ x.length * (2 * (x.length + 1) + 1) := by
  obtain ⟨ss, hs⟩ := (scheduleOK_iff i).mpr ⟨hw.2.2.2.1, hw.1, hf⟩
  have hlen : ss.length ≤ x.length := hs.1.trans_le (decoded_fst_list_length_le hi)
  have hsize : i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨_, _, rfl, _, hr⟩ := decoded_pair_parts hi
    obtain ⟨_, _, rfl, _, hs'⟩ := decoded_pair_parts hr
    obtain ⟨_, k, rfl, _, hk⟩ := decoded_pair_parts hs'
    have h : i.2.2.2.size ≤ k.length + 1 := by
      simpa only [normalizeNat_eq_encode_decode, Option.some.inj hk,
        BinaryNatEncoding.length_encodeNat] using length_normalizeNat_le k
    simp only [List.length_append]
    omega
  have hb := (startBound_iff (i := i) hs.1).mp hs.2.2.1
  refine ⟨ss, hs, (list_nat_encode_length_le ss (x.length + 1) ?_).trans
    (Nat.mul_le_mul_right _ hlen)⟩
  exact fun s h => (Nat.size_le_size (hb s h).le).trans hsize

/-- **PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSequencingWithDelays_mem_NP :
    precedenceConstrainedSequencingWithDelaysDec ∈ Cslib.Complexity.NP
    := by
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have pair := polyDecodable_prod n n
  have hi : PolyDecodable Inst :=
    polyDecodable_prod l (polyDecodable_prod (polyDecodable_list pair) pair)
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ PrecedenceConstrainedSequencingWithDelaysFeasible i)
    (check := fun i ss => 0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ scheduleOK i ss)
    hi l (Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1))
    (fun x => ?_) testSchedule (fun i ss h => ?_) (fun x i hx hg => ?_)
  · cases hd : bitDecode (α := Inst) x <;> simp [precedenceConstrainedSequencingWithDelaysDec, hd]
  · obtain ⟨hD, hK, hs⟩ := h
    obtain ⟨hd, he, hf⟩ := (scheduleOK_iff i).mp ⟨ss, hs⟩
    exact ⟨⟨he, feasible_acyclic hf, hD, hd, hK⟩, hf⟩
  · obtain ⟨ss, hs, hl⟩ := certificate hx hg.1 hg.2
    exact ⟨ss, ⟨hg.1.2.2.1, hg.1.2.2.2.2, hs⟩, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
