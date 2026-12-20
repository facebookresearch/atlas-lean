/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP

A certificate for an instance `(d, A, K)` with `n` jobs is a tuple `(S₁, S₂, E, σ, Z)` of three
lists of natural numbers and two natural numbers; `S₁ⱼ` and `S₂ⱼ` stand for the starting times of
job `j` on `M₁` and on `M₂`. The check `check` accepts it exactly when

* every arc `(j, k)` has `j < |S₂|`, `k < |S₁|` and `S₂ⱼ < S₁ₖ`;
* two arcs have the same tail exactly when they have the same head;
* `S₁`, `S₂` and `E` have `n` entries each, with `S₁ⱼ < S₂ⱼ < Eⱼ` and `dⱼ ≤ Eⱼ` for every job `j`;
* the entries of `S₁` are pairwise distinct, and so are the entries of `S₂`;
* `∑ⱼ dⱼ + K = Z` and `∑ⱼ Eⱼ + σ = Z`.

The schedule that starts job `j` at `S₁ⱼ` on `M₁` and at `S₂ⱼ` on `M₂` then has tardiness
`S₂ⱼ + 1 - dⱼ ≤ Eⱼ - dⱼ` at job `j`, and total tardiness at most `∑ⱼ Eⱼ - ∑ⱼ dⱼ ≤ K`. Starting
times are compared, never enumerated, and the arcs have no cycle because `S₁` increases along
every arc.

* `check_sound`: an accepted certificate gives a well-formed instance and a schedule of total
  tardiness at most `K`, the starting times being the entries of `S₁` and `S₂`.
* `exists_certificate`: a well-formed instance with a schedule of total tardiness at most `K` has
  an accepted certificate, with `Eⱼ = dⱼ + (S₂ⱼ + 1 - dⱼ)` and `Z = ∑ⱼ dⱼ + K`, of at most
  `40 (|x| + 1)²` bits for every bit string `x` that decodes to the instance: every number of the
  certificate is at most `Z`, which has at most `2 |x| + 2` bits.
* `checkRaw`: the check on bit strings. It tests that both strings decode and reads the parts of
  the check on their raw fields, with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`; `checkRaw_eq` relates it to `check`, and
  `polyCheckRaw` shows that it takes polynomial time. The two sums are tested by the SUBSET-SUM
  verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` with the full mask (`sumRaw`), and
  distinctness by the multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` with bound two. Both read lists
  through `canonFrames`, a finite-state scan mapped over the frames that writes each payload in
  canonical form (`canonFrames_eq`); the single numbers of a sum are normalized by
  `Cslib.Complexity.FramedCNF.normalizeNat`.
* `twoProcessorUnitFlowShopChainsTardiness_mem_NP`: TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL
  TARDINESS WITH CHAINS belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan marks marks_frames polyBlocks polyPair polyAppend polyDelimit unframeBits
    unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The certificate `(S₁, S₂, E, σ, Z)`: the starting times on `M₁` and on `M₂`, one number per
job, a slack and a number. -/
private abbrev Certificate := List ℕ × List ℕ × List ℕ × ℕ × ℕ

/-- The check of a certificate `(S₁, S₂, E, σ, Z)` against a decoded instance `(d, A, K)`. -/
private def check (i : TwoProcessorUnitFlowShopChainsTardinessInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun a => decide (a.1 < c.2.1.length) && decide (a.2 < c.1.length) &&
      decide (c.2.1.getD a.1 0 < c.1.getD a.2 0)) &&
    i.2.1.all (fun a => i.2.1.all fun b => decide (a.1 = b.1) == decide (a.2 = b.2)) &&
    (decide (c.1.length = c.2.1.length) && (c.1.zip c.2.1).all fun p => decide (p.1 < p.2)) &&
    (decide (c.2.1.length = c.2.2.1.length) &&
      (c.2.1.zip c.2.2.1).all fun p => decide (p.1 < p.2)) &&
    (decide (i.1.length = c.2.2.1.length) &&
      (i.1.zip c.2.2.1).all fun p => !decide (p.2 < p.1)) &&
    decide c.1.Nodup && decide c.2.1.Nodup && decide (i.1.sum + i.2.2 = c.2.2.2.2) &&
    decide (c.2.2.1.sum + c.2.2.2.1 = c.2.2.2.2)

/-- **Soundness.** An accepted certificate gives a well-formed instance with a schedule of total
tardiness at most `K`: job `j` starts at `S₁ⱼ` on `M₁` and at `S₂ⱼ` on `M₂`. -/
private theorem check_sound {i : TwoProcessorUnitFlowShopChainsTardinessInstance}
    {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ TwoProcessorUnitFlowShopChainsTardinessFeasible i := by
  obtain ⟨d, A, K⟩ := i
  obtain ⟨S₁, S₂, E, σ, Z⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨harc, halign⟩, hl₁, h₁⟩, hl₂, h₂⟩, hlE, hE⟩, hn₁⟩, hn₂⟩, hd⟩, hσ⟩ := h
  -- An entry-wise comparison of two lists, read at one position.
  have at₂ : ∀ {R : ℕ → ℕ → Prop} {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      (∀ p ∈ l₁.zip l₂, R p.1 p.2) → ∀ j < l₁.length, R (l₁.getD j 0) (l₂.getD j 0) := by
    intro R l₁ l₂ hl hz j hj
    have hj' : j < l₂.length := hl ▸ hj
    have := (List.forall₂_iff_zip.mpr ⟨hl, fun hab => hz _ hab⟩).get hj hj'
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
    simpa using this
  have lt₁₂ : ∀ j < d.length, S₁.getD j 0 < S₂.getD j 0 := fun j hj =>
    at₂ (R := (· < ·)) hl₁ h₁ j (by omega)
  have lt₂E : ∀ j < d.length, S₂.getD j 0 < E.getD j 0 := fun j hj =>
    at₂ (R := (· < ·)) hl₂ h₂ j (by omega)
  have ledE : ∀ j < d.length, d.getD j 0 ≤ E.getD j 0 := fun j hj =>
    at₂ (R := fun a b => a ≤ b) hlE hE j hj
  have hstep : ∀ j k : Fin d.length, Arc (d, A, K) j k → S₁.getD j 0 < S₁.getD k 0 :=
    fun j k hjk => (lt₁₂ j j.isLt).trans (harc _ hjk).2
  have hchain : ∀ j k : Fin d.length, Relation.TransGen (Arc (d, A, K)) j k →
      S₁.getD j 0 < S₁.getD k 0 := by
    intro j k hjk
    induction hjk with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  -- Distinct positions of a duplicate-free list hold distinct entries.
  have hinj : ∀ {l : List ℕ}, l.Nodup → l.length = d.length → ∀ j k : Fin d.length, j ≠ k →
      l.getD j 0 + 1 ≤ l.getD k 0 ∨ l.getD k 0 + 1 ≤ l.getD j 0 := by
    intro l hl hlen j k hjk
    have hj : (j : ℕ) < l.length := lt_of_lt_of_eq j.isLt hlen.symm
    have hk : (k : ℕ) < l.length := lt_of_lt_of_eq k.isLt hlen.symm
    have hne : l.getD j 0 ≠ l.getD k 0 := by
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      exact fun he => hjk (Fin.ext (hl.getElem_inj_iff.mp he))
    omega
  have hW1 : ∀ a ∈ A, a.1 < d.length ∧ a.2 < d.length := fun a ha => by
    have := (harc a ha).1
    omega
  refine ⟨⟨hW1, fun a ha b hb hab => Prod.ext hab ((halign a ha b hb).mp hab),
    fun a ha b hb hab => Prod.ext ((halign a ha b hb).mpr hab) hab,
    fun j hj => lt_irrefl _ (hchain j j hj)⟩,
    fun j => S₁.getD j 0, fun j => S₂.getD j 0, hinj hn₁ (by omega), hinj hn₂ (by omega),
    fun j => lt₁₂ j j.isLt, fun j k hjk => (harc _ hjk).2, ?_⟩
  -- The total tardiness is at most `∑ⱼ (Eⱼ - dⱼ) = ∑ⱼ Eⱼ - ∑ⱼ dⱼ ≤ K`.
  have hdue : ∀ j : Fin d.length, dueDate (d, A, K) j = d.getD j 0 := fun j =>
    (List.getD_eq_getElem _ _ j.isLt).symm
  have hsum : ∀ l : List ℕ, l.length = d.length → ∑ j : Fin d.length, l.getD j 0 = l.sum := by
    intro l hl
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hl]) fun k h₁ h₂ => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h₂
  have hsplit : ∑ j : Fin d.length, (E.getD j 0 - d.getD j 0) + ∑ j : Fin d.length, d.getD j 0 =
      ∑ j : Fin d.length, E.getD j 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (ledE j j.isLt)
  have hle : ∑ j : Fin d.length, (S₂.getD j 0 + 1 - dueDate (d, A, K) j) ≤
      ∑ j : Fin d.length, (E.getD j 0 - d.getD j 0) :=
    Finset.sum_le_sum fun j _ => by
      have := lt₂E j j.isLt
      rw [hdue]
      omega
  rw [hsum E hlE.symm, hsum d rfl] at hsplit
  change ∑ j : Fin d.length, (S₂.getD j 0 + 1 - dueDate (d, A, K) j) ≤ K
  omega

/-- **Completeness.** A well-formed instance with a schedule of total tardiness at most `K` has an
accepted certificate, of at most `40 (|x| + 1)²` bits on an encoding `x` of the instance. -/
private theorem exists_certificate {x : List Bool}
    {i : TwoProcessorUnitFlowShopChainsTardinessInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TwoProcessorUnitFlowShopChainsTardinessFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨d, A, K⟩ := i
  obtain ⟨s₁, s₂, hd₁, hd₂, hord, harc, hK⟩ := hf
  obtain ⟨hran, htail, hhead, -⟩ := hw
  -- `T j` is the tardiness of job `j`, and `e j = dⱼ + T j`.
  set T : Fin d.length → ℕ := fun j => s₂ j + 1 - dueDate (d, A, K) j with hT
  set e : Fin d.length → ℕ := fun j => dueDate (d, A, K) j + T j with he
  have hdsum : ∑ j, dueDate (d, A, K) j = d.sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_get d)
  have hesum : (List.ofFn e).sum = d.sum + ∑ j, T j := by
    rw [List.sum_ofFn, ← hdsum, ← Finset.sum_add_distrib]
  have hTK : ∑ j, T j ≤ K := hK
  have hTj : ∀ j, T j ≤ K := fun j =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (T j)) (Finset.mem_univ j)).trans hTK
  have hinj : ∀ {s : Fin d.length → ℕ}, (∀ j k, j ≠ k → s j + 1 ≤ s k ∨ s k + 1 ≤ s j) →
      Function.Injective s := by
    intro s hs j k hjk
    by_contra hne
    have := hs j k hne
    omega
  refine ⟨(List.ofFn s₁, List.ofFn s₂, List.ofFn e, K - ∑ j, T j, d.sum + K), ?_, ?_⟩
  · -- Two lists of values of functions on the jobs, compared position by position.
    have hzip : ∀ {R : ℕ → ℕ → Bool} {f g : Fin d.length → ℕ}, (∀ j, R (f j) (g j) = true) →
        ((List.ofFn f).zip (List.ofFn g)).all (fun p => R p.1 p.2) = true := by
      intro R f g hfg
      refine List.all_eq_true.mpr fun p hp => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip, List.getElem_ofFn]
      exact hfg _
    simp only [check, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨List.all_eq_true.mpr fun a ha => ?_,
      List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_⟩,
      decide_eq_true (by simp),
      hzip (R := fun a b => decide (a < b)) fun j => decide_eq_true (hord j)⟩,
      decide_eq_true (by simp), hzip (R := fun a b => decide (a < b)) fun j => decide_eq_true ?_⟩,
      decide_eq_true (by simp), ?_⟩,
      decide_eq_true (List.nodup_ofFn.mpr (hinj hd₁))⟩,
      decide_eq_true (List.nodup_ofFn.mpr (hinj hd₂))⟩, by simp⟩,
      decide_eq_true ?_⟩
    · obtain ⟨h₁, h₂⟩ := hran a ha
      have h₁' : a.1 < (List.ofFn s₂).length := by simpa using h₁
      have h₂' : a.2 < (List.ofFn s₁).length := by simpa using h₂
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨h₁', h₂'⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ h₁', List.getD_eq_getElem _ _ h₂', List.getElem_ofFn,
        List.getElem_ofFn]
      exact harc ⟨a.1, h₁⟩ ⟨a.2, h₂⟩ (by simpa [Arc] using ha)
    · rw [beq_iff_eq, decide_eq_decide]
      exact ⟨fun h => congrArg Prod.snd (htail a ha b hb h),
        fun h => congrArg Prod.fst (hhead a ha b hb h)⟩
    · simp only [he, hT]
      omega
    · show (d.zip (List.ofFn e)).all (fun p => !decide (p.2 < p.1)) = true
      refine List.all_eq_true.mpr fun p hp => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip, List.getElem_ofFn, he, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      exact Nat.le_add_right _ _
    · show (List.ofFn e).sum + (K - ∑ j, T j) = d.sum + K
      rw [hesum]
      omega
  · -- Every number of the certificate is at most `Z = ∑ⱼ dⱼ + K`, which has at most
    -- `2 |x| + 2` bits. `hsize` repeats the proof of the private `size_decodeNat_le` of
    -- `ConjunctiveBooleanQueryMemNP.lean`.
    have hsize : ∀ p : List Bool, (decodeNat p).size ≤ p.length + 1 := fun p => by
      rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
      exact length_normalizeNat_le p
    obtain ⟨pD, r, hxr, hpD, hr⟩ := decoded_pair_parts hx
    obtain ⟨pA, pK, hrK, -, hpK⟩ := decoded_pair_parts hr
    have hlen : pD.length + 1 + pK.length ≤ x.length := by
      rw [hxr, hrK]
      simp only [List.length_append, length_delimit]
      omega
    have hn : d.length ≤ x.length := decoded_fst_list_length_le hx
    set P := 2 ^ (x.length + 1) with hP
    have hdP : ∀ a ∈ d, a < P := by
      have hs := sum_le_of_decode (fun a : ℕ => a.size - 1) (fun b a hb => by
        have := hsize b
        rw [show decodeNat b = a from Option.some.inj hb] at this
        omega) hpD
      intro a ha
      have := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) ha)).trans hs
      exact (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hKP : K < P := by
      have := hsize pK
      rw [show decodeNat pK = K from Option.some.inj hpK] at this
      exact (Nat.lt_size_self K).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdsP : d.sum ≤ d.length * P := by
      simpa using List.sum_le_length_nsmul d P fun a ha => (hdP a ha).le
    have hZ : (d.sum + K).size ≤ 2 * x.length + 2 := by
      refine Nat.size_le.mpr ?_
      have h₁ : d.length * P ≤ x.length * P := Nat.mul_le_mul_right P hn
      have h₂ : x.length + 1 ≤ P := Nat.lt_two_pow_self.le
      have h₃ : (x.length + 1) * P ≤ P * P := Nat.mul_le_mul_right P h₂
      have h₄ : P * P = 2 ^ (2 * x.length + 2) := by
        rw [hP, ← pow_add]
        ring_nf
      have h₅ : d.sum + K < (x.length + 1) * P := by nlinarith
      calc d.sum + K < (x.length + 1) * P := h₅
        _ ≤ P * P := h₃
        _ = 2 ^ (2 * x.length + 2) := h₄
    have hdj : ∀ j : Fin d.length, dueDate (d, A, K) j ≤ d.sum := fun j =>
      List.le_sum_of_mem (List.get_mem d j)
    have he_le : ∀ j, e j ≤ d.sum + K := fun j => by
      have := hdj j
      have := hTj j
      simp only [he]
      omega
    have hs₂_le : ∀ j, s₂ j ≤ d.sum + K := fun j => by
      have := he_le j
      simp only [he, hT] at this
      omega
    have hs₁_le : ∀ j, s₁ j ≤ d.sum + K := fun j => by
      have := hord j
      have := hs₂_le j
      omega
    have hbound : ∀ f : Fin d.length → ℕ, (∀ j, f j ≤ d.sum + K) →
        (bitEncode (List.ofFn f)).length ≤ d.length * (2 * (2 * x.length + 2) + 1) := by
      intro f hf
      have := list_nat_encode_length_le (List.ofFn f) (2 * x.length + 2) fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (Nat.size_le_size (hf j)).trans hZ
      simpa using this
    have hσ : (K - ∑ j, T j).size ≤ 2 * x.length + 2 :=
      (Nat.size_le_size (by omega : K - ∑ j, T j ≤ d.sum + K)).trans hZ
    have b₁ := hbound s₁ hs₁_le
    have b₂ := hbound s₂ hs₂_le
    have b₃ := hbound e he_le
    have hn' : d.length * (2 * (2 * x.length + 2) + 1) ≤ x.length * (4 * x.length + 5) :=
      Nat.mul_le_mul hn (by omega)
    change (delimit (bitEncode (List.ofFn s₁)) ++ (delimit (bitEncode (List.ofFn s₂)) ++
      (delimit (bitEncode (List.ofFn e)) ++ (delimit (bitEncode (K - ∑ j, T j)) ++
        bitEncode (d.sum + K))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith

/-! ### The check on raw bit strings -/

/-- An arc `a = (j, k)`, read on `delimit S₁ ++ S₂`: `j` is below the number of frames of `S₂`, `k`
below that of `S₁`, and the `j`-th number of `S₂` is below the `k`-th number of `S₁`. -/
private def arcRaw (c a : List Bool) : Bool :=
  frameLt (firstFrame a) (afterFrame c) && frameLt (afterFrame a) (firstFrame c) &&
    decide (decodeNat (frameAt (firstFrame a) (afterFrame c)) <
      decodeNat (frameAt (afterFrame a) (firstFrame c)))

/-- Two arcs `a` and `b`, read on `delimit a ++ b`, that have the same tail exactly when they have
the same head. -/
private def alignRaw (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ==
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

-- The finite-state scan, with states `Bool`, that copies a bit string, remembers its last bit
-- (initially `true`) and appends `true` after a last `false`, mapped over the frames of a list of
-- binary payloads: it writes every payload in canonical form (`canonFrames_eq`). It is a variant of
-- the private normalizing scan `natStep`/`natFinish` of `KAnonymityMemNP.lean`.
local macro "canonFrames" : term =>
  `(frameMap (fun (_q b : Bool) => (b, [b])) (fun z : Bool => if z then [] else [true]) true)

/-- `∑ L + y = z`, for a list `L` of binary payloads and binary payloads `y` and `z`, decided by
the SUBSET-SUM verifier on the canonical numbers of `L` and `y`, the target `z` and the full
mask. -/
private def sumRaw (L y z : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat z) ++ (canonFrames L ++ delimit (normalizeNat y)))
    (marks [true] L ++ [true])

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    allF arcRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame x)) &&
    allF (fun A a => allF alignRaw a A) (firstFrame (afterFrame x)) (firstFrame (afterFrame x)) &&
    all2 (fun _ u v => decide (decodeNat u < decodeNat v)) [] (firstFrame w)
      (firstFrame (afterFrame w)) &&
    all2 (fun _ u v => decide (decodeNat u < decodeNat v)) [] (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) &&
    all2 (fun _ u v => !decide (decodeNat v < decodeNat u)) [] (firstFrame x)
      (firstFrame (afterFrame (afterFrame w))) &&
    FrameCount.countCheck false (canonFrames (firstFrame w)) [true, true] &&
    FrameCount.countCheck false (canonFrames (firstFrame (afterFrame w))) [true, true] &&
    sumRaw (firstFrame x) (afterFrame (afterFrame x))
      (afterFrame (afterFrame (afterFrame (afterFrame w)))) &&
    sumRaw (firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame (afterFrame w))))

/-! ### The raw check reads the decoded instance -/

/-- On a raw list of binary payloads, `canonFrames` writes the canonical encoding of the decoded
list. -/
private theorem canonFrames_eq {L : List Bool} {l : List ℕ} (h : bitDecode L = some l) :
    canonFrames L = bitEncode l := by
  have hscan : ∀ (p : List Bool) (z : Bool),
      scan (fun (_q b : Bool) => (b, [b]))
        (fun z : Bool => if z then ([] : List Bool) else [true]) z p =
          p ++ if p.getLast?.getD z then [] else [true] := by
    intro p
    induction p with
    | nil => intro z; rfl
    | cons b p ih => intro z; simp [scan, ih, List.getLast?_cons]
  rw [decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hbs, frameMap_frames, encode_decoded_nat_blocks]
  refine congrArg List.flatten (List.map_congr_left fun p _ => congrArg delimit ?_)
  rw [hscan, normalizeNat]
  cases hp : p.getLast? with
  | none => simp
  | some b => cases b <;> simp

-- The steps follow the private `countCheck_eq` of `MatchingWithConflictPairsMemNP.lean`.
/-- On a raw list of binary payloads, the multiplicity check with bound two on the canonical
payloads says that the decoded numbers are pairwise distinct. -/
private theorem countCheck_canon {L : List Bool} {l : List ℕ} (h : bitDecode L = some l) :
    FrameCount.countCheck false (canonFrames L) [true, true] = decide l.Nodup := by
  have he : bitEncode l = ((l.map encodeNat).map delimit).flatten := rfl
  have hinj : Function.Injective encodeNat := encodingNatBool.encode_injective
  rw [canonFrames_eq h, he]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  generalize l.map encodeNat = m
  refine ⟨fun hm s => ?_, fun hm s _ => ?_⟩
  · by_cases hs : s ∈ m
    · have := hm s hs
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not] at this
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  · have := hm s
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not]
    omega

/-- On a raw list `L` of binary payloads, `sumRaw L y z` decides `∑ L + y = z`. -/
private theorem sumRaw_eq {L : List Bool} {l : List ℕ} (h : bitDecode L = some l)
    (y z : List Bool) : sumRaw L y z = decide (l.sum + decodeNat y = decodeNat z) := by
  have h' := h
  rw [decode_list_nat] at h'
  obtain ⟨bs, hbs, hl⟩ := Option.map_eq_some_iff.mp h'
  have hm : marks [true] L ++ [true] = List.replicate (l.length + 1) true := by
    rw [blocks_decode_sound hbs, marks_frames, ← hl, List.length_map, List.replicate_succ']
    simp
  have hin : delimit (normalizeNat z) ++ (canonFrames L ++ delimit (normalizeNat y)) =
      Cslib.Complexity.Karp.encodeSS (l ++ [decodeNat y]) (decodeNat z) := by
    have hb : bitEncode l = ((l.map encodeNat).map delimit).flatten := rfl
    rw [canonFrames_eq h, hb, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode,
      normalizeNat_eq_encode_decode]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_map]
    rfl
  rw [sumRaw, hin, hm, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)]
  simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TwoProcessorUnitFlowShopChainsTardinessInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨d, A, K⟩ := i
  obtain ⟨S₁, S₂, E, σ, Z⟩ := c
  obtain ⟨hd, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hK⟩ := decode_pair_fields hx₁
  obtain ⟨h₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨h₂, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hE, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hσ, hZ⟩ := decode_pair_fields hw₃
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have eσ : decodeNat (firstFrame (afterFrame (afterFrame (afterFrame w)))) = σ :=
    Option.some.inj hσ
  have eZ : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame w)))) = Z :=
    Option.some.inj hZ
  -- Reading a raw arc: its two numbers and the entries of `S₂` and `S₁` that they index.
  have arc_eq : ∀ a (jk : ℕ × ℕ), bitDecode a = some jk →
      arcRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w)) a =
        (decide (jk.1 < S₂.length) && decide (jk.2 < S₁.length) &&
          decide (S₂.getD jk.1 0 < S₁.getD jk.2 0)) := by
    rintro a ⟨j, k⟩ ha
    obtain ⟨hj, hk⟩ := decode_pair_fields ha
    have ej : decodeNat (firstFrame a) = j := Option.some.inj hj
    have ek : decodeNat (afterFrame a) = k := Option.some.inj hk
    subst ej ek
    simp only [arcRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode h₁,
      frameLt_decode h₂]
    by_cases hj' : decodeNat (firstFrame a) < S₂.length
    · by_cases hk' : decodeNat (afterFrame a) < S₁.length
      · have e₂ : decodeNat (frameAt (firstFrame a) (firstFrame (afterFrame w))) =
            S₂[decodeNat (firstFrame a)] := Option.some.inj (frameAt_decode h₂ hj')
        have e₁ : decodeNat (frameAt (afterFrame a) (firstFrame w)) =
            S₁[decodeNat (afterFrame a)] := Option.some.inj (frameAt_decode h₁ hk')
        simp [hj', hk', e₁, e₂]
      · simp [hk']
    · simp [hj']
  -- Reading two raw arcs: whether their tails and whether their heads agree.
  have align_eq : ∀ a b (u v : ℕ × ℕ), bitDecode a = some u → bitDecode b = some v →
      alignRaw a b = (decide (u.1 = v.1) == decide (u.2 = v.2)) := by
    rintro a b ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ha hb
    obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    rw [alignRaw, show decodeNat (firstFrame a) = u₁ from Option.some.inj ha₁,
      show decodeNat (afterFrame a) = u₂ from Option.some.inj ha₂,
      show decodeNat (firstFrame b) = v₁ from Option.some.inj hb₁,
      show decodeNat (afterFrame b) = v₂ from Option.some.inj hb₂]
  have lt_eq : ∀ u v (a b : ℕ), bitDecode u = some a → bitDecode v = some b →
      decide (decodeNat u < decodeNat v) = decide (a < b) := fun u v a b hu hv => by
    rw [show decodeNat u = a from Option.some.inj hu, show decodeNat v = b from Option.some.inj hv]
  rw [checkRaw, hx, hw, allF_decode (P := arcRaw) hA fun a jk ha => arc_eq a jk ha,
    allF_decode (P := fun A a => allF alignRaw a A) hA
      (Q := fun u => A.all fun v => decide (u.1 = v.1) == decide (u.2 = v.2))
      fun a u ha => allF_decode hA fun b v hb => align_eq a b u v ha hb,
    all2_decode (P := fun _ u v => decide (decodeNat u < decodeNat v)) h₁ h₂
      (Q := fun a b => decide (a < b)) lt_eq,
    all2_decode (P := fun _ u v => decide (decodeNat u < decodeNat v)) h₂ hE
      (Q := fun a b => decide (a < b)) lt_eq,
    all2_decode (P := fun _ u v => !decide (decodeNat v < decodeNat u)) hd hE
      (Q := fun a b => !decide (b < a)) fun u v a b hu hv => by rw [lt_eq v u b a hv hu],
    countCheck_canon h₁, countCheck_canon h₂, sumRaw_eq hd, sumRaw_eq hE, eK, eσ, eZ]
  rfl

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hcanon : IsPolyTime canonFrames := polyFrameMap _ _ _
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hsum : ∀ {L Y Z : List Bool → List Bool}, IsPolyTime L → IsPolyTime Y → IsPolyTime Z →
      IsPolyTime fun s => sumRaw (L s) (Y s) (Z s) := fun hL hY hZ =>
    (polyPair
      (polyPack (hZ.comp hn) (polyAppend (hL.comp hcanon) ((hY.comp hn).comp polyDelimit)))
      (polyAppend (hL.comp (polyBlocks [] (fun _ => []) (fun _ => [true])))
        (polyConst [true]))).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hdistinct : ∀ {L : List Bool → List Bool}, IsPolyTime L →
      IsPolyTime fun s => FrameCount.countCheck false (canonFrames (L s)) [true, true] :=
    fun hL => (polyPair (hL.comp hcanon) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  have hinst : PolyDecodable TwoProcessorUnitFlowShopChainsTardinessInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hArc : IsPolyTime fun s => arcRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) (hF.comp hA))
      (polyFrameLt (hA.comp hA) (hF.comp hF)))
      (polyNatLt (polyFrameAt (hA.comp hF) (hF.comp hA)) (polyFrameAt (hA.comp hA) (hF.comp hF)))
  have hAlign : IsPolyTime fun s => alignRaw (firstFrame s) (afterFrame s) :=
    combine (· == ·) (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA))
  have hLt := polyNatLt (hA.comp hF) (hA.comp hA)
  have hLe := polyNotB (polyNatLt (hA.comp hA) (hA.comp hF))
  have hd := hX.comp hF
  have hAs := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have h₁ := hW.comp hF
  have h₂ := (hW.comp hA).comp hF
  have h₃ := ((hW.comp hA).comp hA).comp hF
  have h₄ := (((hW.comp hA).comp hA).comp hA).comp hF
  have h₅ := (((hW.comp hA).comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (hinst _ hX) (hcert _ hW))
      (polyAllF hArc (polyPack h₁ h₂) hAs))
      (polyAllF (P := fun A a => allF alignRaw a A) (polyAllF hAlign hA hF) hAs hAs))
      (polyAll2 (P := fun _ u v => decide (decodeNat u < decodeNat v)) hLt (polyConst []) h₁ h₂))
      (polyAll2 (P := fun _ u v => decide (decodeNat u < decodeNat v)) hLt (polyConst []) h₂ h₃))
      (polyAll2 (P := fun _ u v => !decide (decodeNat v < decodeNat u)) hLe (polyConst []) hd h₃))
      (hdistinct h₁)) (hdistinct h₂)) (hsum hd hK h₅)) (hsum h₃ h₄ h₅)

/-! ### NP membership -/

/-- **TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitFlowShopChainsTardiness_mem_NP :
    twoProcessorUnitFlowShopChainsTardinessDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, ?_, fun x => ?_⟩
  · -- Reading the pair encoding is adapted from the private `polyVerify` of
    -- `ConjunctiveBooleanQueryMemNP.lean`.
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    refine polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · cases hx : bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) x with
    | none => simp [twoProcessorUnitFlowShopChainsTardinessDec, hx, checkRaw]
    | some i =>
      simp only [twoProcessorUnitFlowShopChainsTardinessDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, hf⟩
        obtain ⟨c, hc, hlen⟩ := exists_certificate hx hw hf
        refine ⟨bitEncode c, by simpa using hlen, ?_⟩
        rw [checkRaw_eq hx (bitDecode_bitEncode c)]
        exact hc
      · rintro ⟨w, -, hv⟩
        cases hw : bitDecode (α := Certificate) w with
        | none => simp [checkRaw, hw] at hv
        | some c =>
          rw [checkRaw_eq hx hw] at hv
          exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness
