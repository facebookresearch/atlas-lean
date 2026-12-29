/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLatenessDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair

/-!
# TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, MAXIMUM LATENESS, belongs to NP

This module proves `twoMachineUnitNoWaitJobShopReleaseLateness_mem_NP`.

Under the no-wait condition a schedule is fixed by the start time `S_j` of the first operation of
each job: operation `k` of job `j` starts at `S_j + k`. Two operations of distinct jobs meet on
a machine exactly when the intervals `[S_j, S_j + n_j)` overlap and `μ_j + S_j`, `μ_j' + S_j'`
have the same parity. The lateness bound `S_j + n_j - d_j ≤ K` gives `S_j ≤ K⁺ + d⁺_j`, so the
start times have polynomially many bits even though the operation counts are binary.

The certificate lists, for each job, its start time `S_j` together with the half `h_j` and the
parity bit `b_j` of `μ_j + S_j`. It also lists positions to iterate over: the list must contain
zero and, with each position below the number of jobs, its successor. The verifier is assembled
from polynomial-time readers and tests of the framed binary encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded

/-! ### The certificate check -/

private abbrev Inst := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance

/-- Start time `S_j`, half `h_j` and parity bit `b_j` of `μ_j + S_j`. -/
private abbrev Entry := ℕ × ℕ × ℕ

private abbrev Cert := List ℕ × List Entry

private def job (i : Inst) (j : ℕ) : ℕ × ℕ × ℕ × (ℕ × ℕ) := i.1.getD j (0, 0, 0, 0, 0)

private def ent (w : Cert) (j : ℕ) : Entry := w.2.getD j (0, 0, 0)

/-- The checks on one job: well-formedness, release date, lateness and the parity witness. -/
private def JobOK (i : Inst) (w : Cert) (j : ℕ) : Prop :=
  ((job i j).1 = 1 ∨ (job i j).1 = 2) ∧ 0 < (job i j).2.1 ∧ (job i j).2.2.1 ≤ (ent w j).1 ∧
    (ent w j).1 + (job i j).2.1 + (job i j).2.2.2.2 + i.2.2 ≤ i.2.1 + (job i j).2.2.2.1 ∧
    (job i j).1 + (ent w j).1 = (ent w j).2.1 + (ent w j).2.1 + (ent w j).2.2 ∧
    (ent w j).2.2 ≤ 1

/-- Two distinct jobs never meet: their intervals are disjoint or their parities differ. -/
private def Apart (i : Inst) (w : Cert) (j j' : ℕ) : Prop :=
  j = j' ∨ ¬ ((ent w j).1 < (ent w j').1 + (job i j').2.1 ∧
    (ent w j').1 < (ent w j).1 + (job i j).2.1 ∧ (ent w j).2.2 = (ent w j').2.2)

private def check (i : Inst) (w : Cert) : Prop :=
  (∃ z ∈ w.1, z = 0) ∧ ∀ j ∈ w.1, j < i.1.length →
    (∃ m ∈ w.1, m = j + 1) ∧ JobOK i w j ∧ ∀ j' ∈ w.1, j' < i.1.length → Apart i w j j'

private theorem ckJobOK {σ : Type} [BitstringEncoding σ] {I : σ → Inst} {W : σ → Cert}
    {J : σ → ℕ} (hi : Readable I) (hw : Readable W) (hj : Readable J) :
    Test (fun s => JobOK (I s) (W s) (J s)) := by
  have a := hi.fst.get hj (0, 0, 0, 0, 0)
  have e := hw.snd.get hj (0, 0, 0)
  have hd := a.snd.snd.snd
  have hh := e.snd.fst
  exact ((Test.eq a.fst (.const 1)).or (Test.eq a.fst (.const 2))).and <|
    (Test.lt (.const 0) a.snd.fst).and <| (Test.le a.snd.snd.fst e.fst).and <|
    (Test.le (((e.fst.add a.snd.fst).add hd.snd).add hi.snd.snd) (hi.snd.fst.add hd.fst)).and <|
    (Test.eq (a.fst.add e.fst) ((hh.add hh).add e.snd.snd)).and (Test.le e.snd.snd (.const 1))

private theorem ckApart {σ : Type} [BitstringEncoding σ] {I : σ → Inst} {W : σ → Cert}
    {J J' : σ → ℕ} (hi : Readable I) (hw : Readable W) (hj : Readable J) (hj' : Readable J') :
    Test (fun s => Apart (I s) (W s) (J s) (J' s)) := by
  have e := hw.snd.get hj (0, 0, 0)
  have e' := hw.snd.get hj' (0, 0, 0)
  have hn := (hi.fst.get hj (0, 0, 0, 0, 0)).snd.fst
  have hn' := (hi.fst.get hj' (0, 0, 0, 0, 0)).snd.fst
  exact (Test.eq hj hj').or ((Test.lt e.fst (e'.fst.add hn')).and
    ((Test.lt e'.fst (e.fst.add hn)).and (Test.eq e.snd.snd e'.snd.snd))).not

private theorem ckCheck : Test (fun p : Inst × Cert => check p.1 p.2) := by
  have h : Readable (fun p : Inst × Cert => p) := .input
  simp only [check, exists_eq_right, ← every_iff]
  apply Test.every h.snd.fst h.fst.fst.len
  apply Test.and (ckJobOK h.fst.lift h.snd.lift Readable.input.snd)
  apply Test.all h.snd.fst.lift
  exact (Test.lt Readable.input.snd h.fst.fst.len.lift.lift).imp
    (ckApart h.fst.lift.lift h.snd.lift.lift Readable.input.fst.snd Readable.input.snd)

/-! ### Soundness -/

private theorem job_get (i : Inst) (j : Fin i.1.length) : job i j = i.1.get j :=
  List.getD_eq_getElem _ _ j.isLt

private theorem sound {i : Inst} {w : Cert} (h : check i w) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible i := by
  simp only [check, exists_eq_right, ← every_iff] at h
  have ok (j : Fin i.1.length) : JobOK i w j := (h.2 j j.isLt).1
  have apart (j j' : Fin i.1.length) : Apart i w j j' :=
    (h.2 j j.isLt).2 j' (h.1 j' j'.isLt.le) j'.isLt
  have okj (j : Fin i.1.length) := ok j
  simp only [JobOK, job_get] at okj
  refine ⟨?_, fun o => (ent w o.1).1 + o.2.1, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨(okj j).1, (okj j).2.1⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne hm
    have hk := k.isLt
    have hk' := k'.isLt
    by_cases hjj : j = j'
    · subst hjj
      have hv : k.val ≠ k'.val := fun e => hne (congrArg (Sigma.mk j) (Fin.ext e))
      dsimp only
      omega
    · have ha := apart j j'
      unfold Apart at ha
      rw [job_get, job_get] at ha
      have hv : j.val ≠ j'.val := fun e => hjj (Fin.ext e)
      simp only [hv, false_or] at ha
      have oj := okj j
      have oj' := okj j'
      unfold machine at hm
      dsimp only at hm ⊢
      by_contra hc
      have he : (ent w j).1 + k.val = (ent w j').1 + k'.val := by omega
      apply ha
      refine ⟨by omega, by omega, ?_⟩
      split_ifs at hm <;> omega
  · intro j k k' hk
    dsimp only
    omega
  · intro j k hk
    dsimp only
    have := (okj j).2.2.1
    omega
  · intro j k hk
    dsimp only
    have := (okj j).2.2.2.1
    push_cast
    omega

/-! ### Completeness with a short certificate -/

private theorem complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 35 * (x.length + 1) ^ 2 ∧ check i w := by
  obtain ⟨σ, hdis, hnw, hrel, hlate⟩ := hf
  have hn := decoded_fst_list_length_le hx
  obtain ⟨p, r, he, hp, hr⟩ := decoded_pair_parts hx
  have hlen := congrArg List.length he
  rw [List.length_append, length_delimit] at hlen
  have hK : i.2.1 < 2 ^ (x.length + 1) := by
    have hk := NatPair.decoded_payload_length_le hr
    simp only [BinaryNatEncoding.length_encodeNat] at hk
    exact Nat.size_le.mp ((Nat.le_add_right _ _).trans (hk.trans (by omega)))
  -- Each positive due-date component fits in its job's payload.
  have hsum := sum_le_of_decode (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.2.1.size)
    (fun b a hb => by
      obtain ⟨_, _, rfl, -, h₁⟩ := decoded_pair_parts hb
      obtain ⟨_, _, rfl, -, h₂⟩ := decoded_pair_parts h₁
      obtain ⟨_, _, rfl, -, h₃⟩ := decoded_pair_parts h₂
      have hd := NatPair.decoded_payload_length_le h₃
      simp only [BinaryNatEncoding.length_encodeNat] at hd
      simp only [List.length_append, length_delimit]
      exact (Nat.le_add_right _ _).trans (hd.trans (by omega))) hp
  have pos (j : Fin i.1.length) : 0 < (i.1.get j).2.1 := (hw _ (List.get_mem _ j)).2
  have mach (j : Fin i.1.length) : (i.1.get j).1 = 1 ∨ (i.1.get j).1 = 2 :=
    (hw _ (List.get_mem _ j)).1
  let st (j : Fin i.1.length) : ℕ := σ ⟨j, ⟨0, pos j⟩⟩
  let entry (j : Fin i.1.length) : Entry :=
    (st j, ((i.1.get j).1 + st j) / 2, ((i.1.get j).1 + st j) % 2)
  have hσ (j : Fin i.1.length) (k : Fin (i.1.get j).2.1) : σ ⟨j, k⟩ = st j + k := by
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hnw j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih (by omega)]
      rfl
  have hent (j : Fin i.1.length) : ent ([], List.ofFn entry) j = entry j := by
    unfold ent
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hent' (L : List ℕ) (j : Fin i.1.length) : ent (L, List.ofFn entry) j = entry j :=
    hent j
  have late (j : Fin i.1.length) :
      st j + (i.1.get j).2.1 + (i.1.get j).2.2.2.2 + i.2.2 ≤ i.2.1 + (i.1.get j).2.2.2.1 := by
    have h := hlate j ⟨(i.1.get j).2.1 - 1, by have := pos j; omega⟩
      (by have := pos j; dsimp only; omega)
    rw [hσ] at h
    have := pos j
    dsimp only at h
    push_cast at h
    omega
  have small (j : Fin i.1.length) : st j < 2 ^ (x.length + 2) := by
    have hj := (List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun a => a.2.2.2.1.size) (i.1.get_mem j))).trans hsum
    have h₁ : (i.1.get j).2.2.2.1 < 2 ^ (x.length + 1) := Nat.size_le.mp (by omega)
    have := late j
    rw [pow_succ]
    omega
  refine ⟨(List.range (i.1.length + 1), List.ofFn entry), ?_, ?_⟩
  · have hL := bounded_nat_list_encode_length_le (List.range (i.1.length + 1)) (x.length + 1)
      (by simpa using hn) (fun a ha => (List.mem_range.mp ha).trans_le (Nat.succ_le_succ hn))
    have hE : (bitEncode (List.ofFn entry)).length ≤
        listSize x.length (5 * (x.length + 2) + 2) := by
      apply list_bound (by simpa using hn)
      intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      have h₁ := small j
      have h₂ := mach j
      have hp : x.length + 2 < 2 ^ (x.length + 2) := Nat.lt_two_pow_self
      have hs := Nat.size_le.mpr h₁
      have hh : (((i.1.get j).1 + st j) / 2).size ≤ x.length + 2 := Nat.size_le.mpr (by omega)
      have hb := size_le_self (((i.1.get j).1 + st j) % 2)
      simp only [entry, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    refine (pair_bound hL hE).trans ?_
    unfold pairSize listSize
    nlinarith
  · refine ⟨⟨0, by simp, rfl⟩, fun j _ hj => ?_⟩
    let J : Fin i.1.length := ⟨j, hj⟩
    have eJ : job i j = i.1.get J := job_get i J
    have nJ : ent (List.range (i.1.length + 1), List.ofFn entry) j = entry J := hent' _ J
    refine ⟨⟨j + 1, by simp; omega, rfl⟩, ?_, fun j' _ hj' => ?_⟩
    · unfold JobOK
      rw [eJ, nJ]
      have := late J
      have := (hrel J ⟨0, pos J⟩ rfl)
      refine ⟨mach J, pos J, this, by dsimp only [entry]; omega, ?_, ?_⟩ <;>
        dsimp only [entry] <;> omega
    · let J' : Fin i.1.length := ⟨j', hj'⟩
      have eJ' : job i j' = i.1.get J' := job_get i J'
      have nJ' : ent (List.range (i.1.length + 1), List.ofFn entry) j' = entry J' := hent' _ J'
      unfold Apart
      rw [eJ, eJ', nJ, nJ']
      by_cases hjj : j = j'
      · exact Or.inl hjj
      refine Or.inr fun ⟨h₁, h₂, h₃⟩ => ?_
      dsimp only [entry] at h₁ h₂ h₃
      have p₁ := pos J
      have p₂ := pos J'
      have m₁ := mach J
      have m₂ := mach J'
      let t := max (st J) (st J')
      let k : Fin (i.1.get J).2.1 := ⟨t - st J, by omega⟩
      let k' : Fin (i.1.get J').2.1 := ⟨t - st J', by omega⟩
      have hne : (⟨J, k⟩ : Operation i) ≠ ⟨J', k'⟩ := fun e =>
        hjj (congrArg (fun o : Operation i => o.1.val) e)
      have hm : machine i ⟨J, k⟩ = machine i ⟨J', k'⟩ := by
        unfold machine
        dsimp only [k, k', t]
        split_ifs <;> omega
      have hs := hdis _ _ hne hm
      rw [hσ, hσ] at hs
      dsimp only [k, k', t] at hs
      omega

/-- **TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, MAXIMUM LATENESS, belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineUnitNoWaitJobShopReleaseLateness_mem_NP :
    twoMachineUnitNoWaitJobShopReleaseLatenessDec ∈ Cslib.Complexity.NP := by
  refine DecodedInputTests.mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible i)
    (fun _ hg => hg.comp (Decodable.isSome (α := Inst)))
    (fun _ hg => hg.comp (Decodable.isSome (α := Cert)))
    (Polynomial.C 35 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) ckCheck (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [twoMachineUnitNoWaitJobShopReleaseLatenessDec, hx]
  · obtain ⟨c, hc, hv⟩ := complete hx h.1 h.2
    exact ⟨c, hv, by simpa using hc⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness
