/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES belongs to NP

This module proves `twoMachineFlowShopTwoDelayValues_mem_NP`: the decision problem TWO-MACHINE FLOW
SHOP WITH TWO DELAY VALUES (`F2|lⱼ ∈ {T₁, T₂}|Cmax`) belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open FlowShopScheduling.Verification (check check_iff outerD outerD_iff localD_iff pairD_iff)

private abbrev Inst := TwoMachineFlowShopTwoDelayValuesInstance

-- A certificate: a FLOW-SHOP SCHEDULING instance `(m, L, D)`, meant to have two processors, the two
-- task lengths of every job in `L` and the bound as deadline, and the start times of every job on
-- `M₁` and on `M₂`.
private abbrev Cert := (ℕ × List (List ℕ) × ℕ) × List (List ℕ)

/-! ### The check on decoded instances -/

private def delayAllowed (i : Inst) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.2.2 = i.1) || decide (t.2.2 = i.2.1)

-- The job has no work and no delay.
private def allZero (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.1 + t.2.1 + t.2.2 = 0)

-- The listed task lengths `r` are those of the job `t`.
private def lengthsAgree (r : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (r.getD 0 0 = t.1) && decide (r.getD 1 0 = t.2.1)

-- With the start times `r`, the job `t` starts on `M₂` no earlier than its delay after its
-- completion on `M₁`.
private def delayKept (r : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (r.getD 0 0 + t.1 + t.2.2 ≤ r.getD 1 0)

-- For a positive bound the schedule must pass FLOW-SHOP SCHEDULING's check on the instance of the
-- certificate, which must be the intended one; for the bound `0` only jobs without work fit, and
-- the certificate plays no role.
private def fits (i : Inst) (c : Cert) : Bool :=
  i.2.2.1.all (delayAllowed i) &&
    if i.2.2.2 = 0 then i.2.2.1.all allZero
    else decide (0 < c.1.1) && decide (0 < c.1.2.2) && outerD c.1.1 c.1.2.2 c.1.2.1 c.2 &&
      decide (c.1.1 = 2) && decide (c.1.2.2 = i.2.2.2) &&
      (decide (c.1.2.1.length = i.2.2.1.length) &&
        (c.1.2.1.zip i.2.2.1).all fun p => lengthsAgree p.1 p.2) &&
      (decide (c.2.length = i.2.2.1.length) && (c.2.zip i.2.2.1).all fun p => delayKept p.1 p.2)

private theorem fits_sound {i : Inst} {c : Cert} (h : fits i c = true) :
    WellFormed i ∧ TwoMachineFlowShopTwoDelayValuesFeasible i := by
  obtain ⟨T₁, T₂, jobs, K⟩ := i
  obtain ⟨⟨m, L, D⟩, S⟩ := c
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hwf, h⟩ := h
  refine ⟨fun t ht => by simpa [delayAllowed] using hwf t ht, ?_⟩
  have hget (j : ℕ) (hj : j < jobs.length) : jobs.getD j (0, 0, 0) = jobs[j] :=
    List.getD_eq_getElem _ _ hj
  split_ifs at h with hK
  · -- Nothing has to be done: every job starts at time `0` on both machines.
    have hz (j : ℕ) (hj : j < jobs.length) : jobs[j].1 = 0 ∧ jobs[j].2.1 = 0 ∧ jobs[j].2.2 = 0 := by
      have := List.all_eq_true.mp h _ (List.getElem_mem hj)
      simp only [allZero, decide_eq_true_eq] at this
      omega
    refine ⟨fun _ => 0, fun _ => 0, fun j hj => ?_, fun j hj k _ _ => ?_, fun j hj k _ _ => ?_,
      fun j hj => ?_⟩ <;> simp only [hget j hj] <;> simp [hz j hj, hK]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, ho⟩, hm⟩, hDK⟩, hL, hLa⟩, hS, hSa⟩ := h
    subst hm
    rw [hDK] at ho
    obtain ⟨-, hloc, hpair⟩ := (outerD_iff 2 K L S).mp ho
    -- Read the certificate at a job `j`: its lengths, its start times and FLOW-SHOP SCHEDULING's
    -- conditions on them.
    have hrow (j : ℕ) (hj : j < jobs.length) :
        (L.getD j []).getD 0 0 = (jobs.getD j (0, 0, 0)).1 ∧
          (L.getD j []).getD 1 0 = (jobs.getD j (0, 0, 0)).2.1 ∧
          (S.getD j []).getD 0 0 + (jobs.getD j (0, 0, 0)).1 + (jobs.getD j (0, 0, 0)).2.2 ≤
            (S.getD j []).getD 1 0 ∧
          (L.getD j []).length = 2 := by
      have hjL : j < L.length := hL ▸ hj
      have hjS : j < S.length := hS ▸ hj
      have ha := hLa (L[j], jobs[j]) (List.mem_iff_getElem.mpr ⟨j, by simp [hjL, hj], by simp⟩)
      have hd := hSa (S[j], jobs[j]) (List.mem_iff_getElem.mpr ⟨j, by simp [hjS, hj], by simp⟩)
      simp only [lengthsAgree, delayKept, Bool.and_eq_true, decide_eq_true_eq] at ha hd
      rw [List.getD_eq_getElem _ _ hjL, List.getD_eq_getElem _ _ hjS, hget j hj]
      have hl := ((localD_iff K none _ _ 2).mp (hloc j hjL)).1
      rw [List.getD_eq_getElem _ _ hjL] at hl
      exact ⟨ha.1, ha.2, hd, hl⟩
    -- The two columns of FLOW-SHOP SCHEDULING's pairwise condition are the two machines.
    have hsep (j k : ℕ) (hjk : j < k) (hk : k < jobs.length) (q : ℕ) (hq : q < 2) :
        (S.getD j []).getD q 0 + (L.getD j []).getD q 0 ≤ (S.getD k []).getD q 0 ∨
          (S.getD k []).getD q 0 + (L.getD k []).getD q 0 ≤ (S.getD j []).getD q 0 := by
      have hp := (pairD_iff _ _ _ _).mp (hpair j k hjk (hL ▸ hk))
      exact hp.2.2.2 q (by rw [(hrow j (by omega)).2.2.2]; exact hq)
    refine ⟨fun j => (S.getD j []).getD 0 0, fun j => (S.getD j []).getD 1 0, fun j hj => ?_,
      fun j hj k hk hjk => ?_, fun j hj k hk hjk => ?_, fun j hj => (hrow j hj).2.2.1⟩
    · have hjL : j < L.length := hL ▸ hj
      have := ((localD_iff K none _ _ 2).mp (hloc j hjL)).2.2.1 1 (by omega)
      rw [← (hrow j hj).2.1]
      exact this
    · rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
      · have := hsep j k hlt hk 0 (by omega)
        rwa [(hrow j hj).1, (hrow k hk).1] at this
      · have := hsep k j hlt hj 0 (by omega)
        rw [(hrow j hj).1, (hrow k hk).1] at this
        exact this.symm
    · rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
      · have := hsep j k hlt hk 1 (by omega)
        rwa [(hrow j hj).2.1, (hrow k hk).2.1] at this
      · have := hsep k j hlt hj 1 (by omega)
        rw [(hrow j hj).2.1, (hrow k hk).2.1] at this
        exact this.symm

-- The certificate of a schedule: FLOW-SHOP SCHEDULING's instance with two processors, the task
-- lengths of the jobs and the bound `K`, and the two start times of every job.
private def certOf (jobs : List (ℕ × ℕ × ℕ)) (K : ℕ) (σ₁ σ₂ : ℕ → ℕ) : Cert :=
  ((2, jobs.map fun t => [t.1, t.2.1], K), List.ofFn fun j : Fin jobs.length => [σ₁ j, σ₂ j])

private theorem fits_complete {i : Inst} (hw : WellFormed i)
    (hf : TwoMachineFlowShopTwoDelayValuesFeasible i) :
    ∃ c : Cert, fits i c = true ∧ c.1.1 ≤ 2 ∧ c.1.2.2 ≤ i.2.2.2 ∧
      c.1.2.1.length ≤ i.2.2.1.length ∧ c.2.length ≤ i.2.2.1.length ∧
      ∀ r ∈ c.1.2.1 ++ c.2, r.length = 2 ∧ ∀ a ∈ r, a ≤ i.2.2.2 := by
  obtain ⟨T₁, T₂, jobs, K⟩ := i
  obtain ⟨σ₁, σ₂, hdone, h₁, h₂, hdel⟩ := hf
  have hget (j : ℕ) (hj : j < jobs.length) : jobs.getD j (0, 0, 0) = jobs[j] :=
    List.getD_eq_getElem _ _ hj
  have hwf : jobs.all (delayAllowed (T₁, T₂, jobs, K)) = true :=
    List.all_eq_true.mpr fun t ht => by simpa [delayAllowed] using hw t ht
  -- Each job's delay and tasks fit between its start on `M₁` and the bound.
  have hle (j : ℕ) (hj : j < jobs.length) :
      σ₁ j + jobs[j].1 + jobs[j].2.2 ≤ σ₂ j ∧ σ₂ j + jobs[j].2.1 ≤ K := by
    have a := hdel j hj
    have b := hdone j hj
    simp only [hget j hj] at a b
    exact ⟨a, b⟩
  by_cases hK : K = 0
  · refine ⟨((0, [], 0), []), ?_, by simp, by simp, by simp, by simp, by simp⟩
    have hz : jobs.all allZero = true := List.all_eq_true.mpr fun t ht => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      have := hle j hj
      simp only [allZero, decide_eq_true_eq]
      omega
    subst hK
    simp [fits, hwf, hz]
  · have hL (j : ℕ) (hj : j < jobs.length) :
        (certOf jobs K σ₁ σ₂).1.2.1.getD j [] = [jobs[j].1, jobs[j].2.1] := by
      simp [certOf, hj]
    have hS (j : ℕ) (hj : j < jobs.length) :
        (certOf jobs K σ₁ σ₂).2.getD j [] = [σ₁ j, σ₂ j] := by
      simp [certOf, hj]
    refine ⟨certOf jobs K σ₁ σ₂, ?_, by simp [certOf], by simp [certOf], by simp [certOf],
      by simp [certOf], ?_⟩
    · simp only [fits, hwf, hK, ↓reduceIte, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨by simp [certOf], by simp [certOf, Nat.pos_of_ne_zero hK]⟩,
        (outerD_iff 2 K _ _).mpr ⟨by simp [certOf], fun j hj => ?_, fun j k hjk hk => ?_⟩⟩,
        rfl⟩, rfl⟩, by simp [certOf], fun p hp => ?_⟩, by simp [certOf], fun p hp => ?_⟩
      · have hj' : j < jobs.length := by simpa [certOf] using hj
        have := hle j hj'
        rw [hL j hj', hS j hj']
        refine (localD_iff K none _ _ 2).mpr ⟨rfl, rfl, fun q hq => ?_, fun q hq => ?_,
          fun v hv => by cases hv⟩
        · interval_cases q <;> simp <;> omega
        · obtain rfl : q = 0 := by omega
          simp
          omega
      · have hk' : k < jobs.length := by simpa [certOf] using hk
        have hj' : j < jobs.length := by omega
        have hne : j ≠ k := by omega
        have m₁ := h₁ j hj' k hk' hne
        have m₂ := h₂ j hj' k hk' hne
        simp only [hget j hj', hget k hk'] at m₁ m₂
        rw [hL j hj', hS j hj', hL k hk', hS k hk']
        refine (pairD_iff _ _ _ _).mpr ⟨rfl, rfl, rfl, fun q hq => ?_⟩
        simp only [List.length_cons, List.length_nil] at hq
        interval_cases q
        · simpa using m₁
        · simpa using m₂
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hj' : j < jobs.length := by simpa [certOf] using hj
        simp [lengthsAgree, certOf]
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hj' : j < jobs.length := by simpa [certOf] using hj
        simpa [delayKept, certOf] using (hle j hj').1
    · intro r hr
      simp only [certOf, List.mem_append, List.mem_map, List.mem_ofFn] at hr
      rcases hr with ⟨t, ht, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        have := hle j hj
        refine ⟨rfl, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · have := hle j j.2
        refine ⟨rfl, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega

/-! ### The certificate is short -/

private theorem cert_short {x : List Bool} {i : Inst} (hx : bitDecode x = some i) {c : Cert}
    (hm : c.1.1 ≤ 2) (hD : c.1.2.2 ≤ i.2.2.2) (h₁ : c.1.2.1.length ≤ i.2.2.1.length)
    (h₂ : c.2.length ≤ i.2.2.1.length)
    (hc : ∀ r ∈ c.1.2.1 ++ c.2, r.length = 2 ∧ ∀ a ∈ r, a ≤ i.2.2.2) :
    (bitEncode c).length ≤ 60 * (x.length + 1) ^ 2 := by
  obtain ⟨T₁, T₂, jobs, K⟩ := i
  obtain ⟨⟨m, L, D⟩, S⟩ := c
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hJ, hK⟩ := decode_pair_fields hx₂
  -- The number of jobs and the size of the bound are at most the length of the instance.
  have hn : jobs.length ≤ x.length := by
    have e₁ := length_frames (afterFrame (afterFrame x))
    have e₂ := length_afterFrame_le (afterFrame x)
    have e₃ := length_afterFrame_le x
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hJ
    omega
  have hs : K.size ≤ x.length + 1 := by
    have e : decodeNat (afterFrame (afterFrame (afterFrame x))) = K := Option.some.inj hK
    have := MinimumEquivalentDigraph.size_decodeNat_le (afterFrame (afterFrame (afterFrame x)))
    rw [e] at this
    have e₁ := length_afterFrame_le (afterFrame (afterFrame x))
    have e₂ := length_afterFrame_le (afterFrame x)
    have e₃ := length_afterFrame_le x
    omega
  -- Every row of `L` and `S` has two entries of binary size at most that of `K`, so at most
  -- `4 K.size + 2` bits.
  have hrows (rows : List (List ℕ)) (hsub : ∀ r ∈ rows, r ∈ L ++ S) :
      (bitEncode rows).length ≤ rows.length * (8 * K.size + 5) := by
    have h := MinimumEquivalentDigraph.length_encode_list_le rows (4 * K.size + 2) fun r hr => by
      have hrow := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le r K.size
        fun a ha => Nat.size_le_size ((hc r (hsub r hr)).2 a ha)
      rw [(hc r (hsub r hr)).1] at hrow
      omega
    rwa [show 2 * (4 * K.size + 2) + 1 = 8 * K.size + 5 by omega] at h
  have hL := hrows L fun r hr => List.mem_append_left _ hr
  have hS := hrows S fun r hr => List.mem_append_right _ hr
  have hm' : (bitEncode m).length ≤ 2 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hm).trans (by decide)
  have hD' : (bitEncode D).length ≤ x.length + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hD).trans hs
  change (delimit (delimit (bitEncode m) ++ (delimit (bitEncode L) ++ bitEncode D)) ++
    bitEncode S).length ≤ _
  simp only [List.length_append, length_delimit]
  have a : L.length * (8 * K.size + 5) ≤ x.length * (8 * (x.length + 1) + 5) :=
    Nat.mul_le_mul (h₁.trans hn) (by omega)
  have b : S.length * (8 * K.size + 5) ≤ x.length * (8 * (x.length + 1) + 5) :=
    Nat.mul_le_mul (h₂.trans hn) (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

-- A raw instance is `δ(T₁) δ(T₂) δ(J) K` with the raw jobs `J`, and a raw job is `δ(p₁) δ(p₂) l`.
local notation "jobsRaw" x:max => firstFrame (afterFrame (afterFrame x))
local notation "boundRaw" x:max => afterFrame (afterFrame (afterFrame x))

-- The delay of the raw job `t` is one of the two values at the front of the raw instance `x`.
private def delayAllowedRaw (x t : List Bool) : Bool :=
  let l := decodeNat (afterFrame (afterFrame t))
  decide (l = decodeNat (firstFrame x)) || decide (l = decodeNat (firstFrame (afterFrame x)))

-- The sum of the two task lengths and the delay of the raw job `t`, formed as a canonical numeral,
-- is `0`.
private def allZeroRaw (t : List Bool) : Bool :=
  decide (decodeNat (encodeNat (decodeNat (encodeNat (decodeNat (firstFrame t) +
    decodeNat (firstFrame (afterFrame t)))) + decodeNat (afterFrame (afterFrame t)))) =
      decodeNat [])

-- The raw row `r` lists the two task lengths of the raw job `t`, compared by value.
private def lengthsAgreeRaw (r t : List Bool) : Bool :=
  let same (u v : List Bool) := decide (decodeNat u = decodeNat v)
  same (firstFrame r) (firstFrame t) && same (firstFrame (afterFrame r)) (firstFrame (afterFrame t))

-- The sum `σ₁ + p₁ + l`, formed as a canonical numeral, is at most `σ₂`.
private def delayKeptRaw (r t : List Bool) : Bool :=
  !decide (decodeNat (firstFrame (afterFrame r)) <
    decodeNat (encodeNat (decodeNat (encodeNat (decodeNat (firstFrame r) +
      decodeNat (firstFrame t))) + decodeNat (afterFrame (afterFrame t)))))

-- The raw certificate is `δ(δ(m) δ(L) D) S`; FLOW-SHOP SCHEDULING's check runs on `δ(m) δ(L) D`.
private def fitsRaw (x w : List Bool) : Bool :=
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := Cert) w).isSome &&
    allF delayAllowedRaw x (jobsRaw x) &&
      if decide (decodeNat (boundRaw x) = decodeNat []) then
        allF (fun _ t => allZeroRaw t) x (jobsRaw x)
      else check (firstFrame w) (afterFrame w) &&
        decide (decodeNat (firstFrame (firstFrame w)) = decodeNat (encodeNat 2)) &&
        decide (decodeNat (afterFrame (afterFrame (firstFrame w))) = decodeNat (boundRaw x)) &&
        all2 (fun _ => lengthsAgreeRaw) x (firstFrame (afterFrame (firstFrame w))) (jobsRaw x) &&
        all2 (fun _ => delayKeptRaw) x (afterFrame w) (jobsRaw x)

-- The first two frames of a raw list of numbers hold its first two entries, `0` past its end.
private theorem row_fields {r : List Bool} {row : List ℕ} (h : bitDecode r = some row) :
    decodeNat (firstFrame r) = row.getD 0 0 ∧
      decodeNat (firstFrame (afterFrame r)) = row.getD 1 0 := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps]
  have f₁ (p : List Bool) : firstFrame (delimit p) = p := by
    simpa using firstFrame_delimit p []
  have f₂ (p : List Bool) : afterFrame (delimit p) = [] := by
    simpa using afterFrame_delimit p []
  rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩ <;> refine ⟨?_, ?_⟩ <;>
    simp [f₁, f₂, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_zero_iff]

private theorem fitsRaw_eq {x w : List Bool} {i : Inst} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : fitsRaw x w = fits i c := by
  obtain ⟨T₁, T₂, jobs, K⟩ := i
  obtain ⟨⟨m, L, D⟩, S⟩ := c
  obtain ⟨h₁, hx₁⟩ := decode_pair_fields hx
  obtain ⟨h₂, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hJ, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hX, hS⟩ := decode_pair_fields hw
  obtain ⟨hm, hX₁⟩ := decode_pair_fields hX
  obtain ⟨hL, hD⟩ := decode_pair_fields hX₁
  have eK : decodeNat (boundRaw x) = K := Option.some.inj hK
  have em : decodeNat (firstFrame (firstFrame w)) = m := Option.some.inj hm
  have eD : decodeNat (afterFrame (afterFrame (firstFrame w))) = D := Option.some.inj hD
  -- The three fields of a raw job.
  have job_fields {t : List Bool} {a : ℕ × ℕ × ℕ} (h : bitDecode t = some a) :
      decodeNat (firstFrame t) = a.1 ∧ decodeNat (firstFrame (afterFrame t)) = a.2.1 ∧
        decodeNat (afterFrame (afterFrame t)) = a.2.2 := by
    obtain ⟨p₁, p₂, l⟩ := a
    obtain ⟨e₁, e₂⟩ := decode_pair_fields h
    obtain ⟨e₃, e₄⟩ := decode_pair_fields e₂
    exact ⟨Option.some.inj e₁, Option.some.inj e₃, Option.some.inj e₄⟩
  have ewf : allF delayAllowedRaw x (jobsRaw x) = jobs.all (delayAllowed (T₁, T₂, jobs, K)) :=
    allF_decode hJ fun t a ht => by
      have e₁ : decodeNat (firstFrame x) = T₁ := Option.some.inj h₁
      have e₂ : decodeNat (firstFrame (afterFrame x)) = T₂ := Option.some.inj h₂
      simp only [delayAllowedRaw]
      rw [(job_fields ht).2.2, e₁, e₂]
      rfl
  have ez : allF (fun _ t => allZeroRaw t) x (jobsRaw x) = jobs.all allZero :=
    allF_decode hJ fun t a ht => by
      obtain ⟨e₁, e₂, e₃⟩ := job_fields ht
      show allZeroRaw t = _
      rw [allZeroRaw, e₁, e₂, decode_encodeNat, e₃, decode_encodeNat]
      rfl
  have ela : all2 (fun _ => lengthsAgreeRaw) x (firstFrame (afterFrame (firstFrame w)))
      (jobsRaw x) =
      (decide (L.length = jobs.length) && (L.zip jobs).all fun p => lengthsAgree p.1 p.2) :=
    all2_decode hL hJ fun r t row a hr ht => by
      show lengthsAgreeRaw r t = _
      simp only [lengthsAgreeRaw]
      rw [(row_fields hr).1, (row_fields hr).2, (job_fields ht).1, (job_fields ht).2.1]
      rfl
  have edk : all2 (fun _ => delayKeptRaw) x (afterFrame w) (jobsRaw x) =
      (decide (S.length = jobs.length) && (S.zip jobs).all fun p => delayKept p.1 p.2) :=
    all2_decode hS hJ fun r t row a hr ht => by
      show delayKeptRaw r t = _
      rw [delayKeptRaw, decode_encodeNat, decode_encodeNat, (row_fields hr).1, (row_fields hr).2,
        (job_fields ht).1, (job_fields ht).2.2, delayKept, Bool.eq_iff_iff, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  have efs : check (firstFrame w) (afterFrame w) =
      (decide (0 < m) && decide (0 < D) && outerD m D L S) := by
    rw [Bool.eq_iff_iff, check_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨m', J, D', sch, e₁, e₂, h₁, h₂, ho⟩
      rw [hX] at e₁
      obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ L = J ∧ D = D' := by simpa using e₁
      obtain rfl : sch = S := Option.some.inj (e₂.symm.trans hS)
      exact ⟨⟨h₁, h₂⟩, ho⟩
    · rintro ⟨⟨h₁, h₂⟩, ho⟩
      exact ⟨m, L, D, S, hX, hS, h₁, h₂, ho⟩
  unfold fitsRaw fits
  rw [hx, hw, ewf, eK, show decodeNat [] = 0 from rfl]
  by_cases hK0 : K = 0
  · simp [hK0, ez]
  · simp only [hK0, decide_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
      Bool.true_and, efs, em, eD, decode_encodeNat, ela, edk]

/-! ### The raw check is polynomial-time -/

private theorem polyFitsRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => fitsRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJ : IsPolyTime fun s => jobsRaw (X s) := ((hX.comp hA).comp hA).comp hF
  have hK : IsPolyTime fun s => boundRaw (X s) := ((hX.comp hA).comp hA).comp hA
  have hdi : IsPolyTime fun s => (bitDecode (α := Inst) (X s)).isSome :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)) X hX
  have hdc : IsPolyTime fun s => (bitDecode (α := Cert) (W s)).isSome :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)) (polyDecodable_list (polyDecodable_list polyDecodable_nat)) W hW
  -- The tests on one raw job `t`, read on `δ(c) t` and on `δ(c) δ(r) t`.
  have hwf : IsPolyTime fun s => delayAllowedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ((hA.comp hA).comp hA) (hF.comp hF))
      (polyNatEq ((hA.comp hA).comp hA) ((hF.comp hA).comp hF))
  have h0 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hz : IsPolyTime fun s => allZeroRaw (afterFrame s) :=
    polyNatEq (polyEncodeAdd (polyEncodeAdd (hA.comp hF) ((hA.comp hA).comp hF))
      ((hA.comp hA).comp hA)) h0
  have hR : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hT : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hla : IsPolyTime fun s => lengthsAgreeRaw (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatEq (hR.comp hF) (hT.comp hF))
      (polyNatEq ((hR.comp hA).comp hF) ((hT.comp hA).comp hF))
  have hdk : IsPolyTime fun s => delayKeptRaw (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt ((hR.comp hA).comp hF)
      (polyEncodeAdd (polyEncodeAdd (hR.comp hF) (hT.comp hF)) ((hT.comp hA).comp hA)))
  have hX' := hW.comp hF
  have hfs : IsPolyTime fun s => check (firstFrame (W s)) (afterFrame (W s)) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hX' (hW.comp hA)).comp
      FlowShopScheduling.Verification.isPolyTime_check
  have h2 : IsPolyTime fun s => decide (decodeNat (firstFrame (firstFrame (W s))) =
      decodeNat (encodeNat 2)) :=
    polyNatEq (hX'.comp hF) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
  have hDK : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame (firstFrame (W s)))) =
      decodeNat (boundRaw (X s))) :=
    polyNatEq ((hX'.comp hA).comp hA) hK
  exact combine Bool.and (combine Bool.and (combine Bool.and hdi hdc) (polyAllF hwf hX hJ))
    (polyIteB (polyNatEq hK h0) (polyAllF (P := fun _ t => allZeroRaw t) hz hX hJ)
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hfs h2) hDK)
        (polyAll2 (P := fun _ => lengthsAgreeRaw) hla hX ((hX'.comp hA).comp hF) hJ))
        (polyAll2 (P := fun _ => delayKeptRaw) hdk hX (hW.comp hA) hJ)))

/-! ### Membership in NP -/

/-- **TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineFlowShopTwoDelayValues_mem_NP :
    twoMachineFlowShopTwoDelayValuesDec ∈ Cslib.Complexity.NP := by
  classical
  have hv : IsPolyTime fun q : List Bool × List Bool => fitsRaw q.1 q.2 := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyFitsRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, fun q => fitsRaw q.1 q.2, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoMachineFlowShopTwoDelayValuesDec, hx, fitsRaw]
  | some i =>
    simp only [twoMachineFlowShopTwoDelayValuesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hm, hD, h₁, h₂, hb⟩ := fits_complete hw hf
      refine ⟨bitEncode c, by simpa using cert_short hx hm hD h₁ h₂ hb, ?_⟩
      rw [fitsRaw_eq hx (bitDecode_bitEncode c)]
      exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [fitsRaw, hw] at hv
      | some c =>
        rw [fitsRaw_eq hx hw] at hv
        exact fits_sound hv

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
