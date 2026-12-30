/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# NP membership for two-processor unit no-wait job-shop completion time with chains

A certificate records one start per job, job lengths, and running completion-time totals.
Task starts are the job start plus the task position. A list of indices supports bounded
checks of all tasks and arcs. The verifier uses polynomial-time operations on binary payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open JobShopScheduling (Task taskLength taskProcessor)

private abbrev Input := TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ

private def jobAt (i : Input) (j : ℕ) := i.1.2.1.getD j []
private def opAt (i : Input) (j k : ℕ) := (jobAt i j).getD k (0, 0)
private def count (w : Cert) (j : ℕ) := w.2.2.1.getD j 0
private def total (w : Cert) (j : ℕ) := w.2.2.2.getD j 0

private def Valid (i : Input) (w : Cert) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ (∃ z ∈ w.1, z = 0) ∧
  (∀ j ∈ w.1, j < i.1.2.1.length →
    0 < count w j ∧ (jobAt i j).length = count w j ∧
    (∃ u ∈ w.1, j + 1 = u ∧
      total w j + (w.2.1.getD j 0 + count w j) = total w u ∧ total w u ≤ i.1.2.2) ∧
    ∀ k ∈ w.1, k < count w j →
      (∃ v ∈ w.1, k + 1 = v) ∧ (opAt i j k).1 = 1 ∧
      1 ≤ (opAt i j k).2 ∧ (opAt i j k).2 ≤ 2 ∧
      (∀ v ∈ w.1, v < count w j → k + 1 = v → (opAt i j k).2 ≠ (opAt i j v).2) ∧
      ∀ j' ∈ w.1, j' < i.1.2.1.length → ∀ k' ∈ w.1, k' < count w j' →
        (opAt i j k).2 = (opAt i j' k').2 →
        w.2.1.getD j 0 + k = w.2.1.getD j' 0 + k' → j = j' ∧ k = k') ∧
  (∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length ∧
    w.2.1.getD a.1 0 + count w a.1 ≤ w.2.1.getD a.2 0) ∧
  ∀ a ∈ i.2, ∀ b ∈ i.2,
    (a.1 = b.1 → a.2 = b.2) ∧ (a.2 = b.2 → a.1 = b.1)

private theorem validTester : Tests (fun q : Input × Cert => Valid q.1 q.2) := by
  unfold Valid opAt jobAt count total
  repeat' first
    | apply Tests.both
    | apply Reads.all
    | apply Reads.ex
    | apply Tests.neg
    | apply Tests.imp
    | apply Reads.ltLen
    | apply Reads.lenEq
    | apply Reads.lt
    | apply Reads.le
    | apply Reads.eq
    | exact source
    | apply Reads.left
    | apply Reads.right
    | apply Reads.getD
    | apply Reads.add
    | exact fixed _

/-- Successor closure supplies every index up to the requested boundary. -/
private theorem covers {I : List ℕ} {n : ℕ} (hz : 0 ∈ I)
    (hs : ∀ j ∈ I, j < n → ∃ u ∈ I, j + 1 = u) : ∀ j ≤ n, j ∈ I := by
  intro j hj
  induction j with
  | zero => exact hz
  | succ j ih =>
    obtain ⟨u, hu, he⟩ := hs j (ih (by omega)) (by omega)
    simpa only [← he] using hu

private theorem jobAt_fin (i : Input) (j : Fin i.1.2.1.length) :
    jobAt i j = i.1.2.1.get j := by
  exact List.getD_eq_getElem _ _ j.isLt

private theorem opAt_fin (i : Input) (t : Task i.1) :
    opAt i t.1 t.2 = (i.1.2.1.get t.1).get t.2 := by
  unfold opAt
  rw [jobAt_fin]
  exact List.getD_eq_getElem _ _ t.2.isLt

private theorem valid_sound {i : Input} {w : Cert} (h : Valid i w) :
    WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i := by
  obtain ⟨hm, hK, ⟨z, hz, rfl⟩, hj, ha, hu⟩ := h
  have jobs := covers hz (fun j hI hn => by
    obtain ⟨u, h, he, -⟩ := (hj j hI hn).2.2.1
    exact ⟨u, h, he⟩)
  have job (j : Fin i.1.2.1.length) := hj j (jobs j j.isLt.le) j.isLt
  have len (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length = count w j := by
    simpa only [jobAt_fin] using (job j).2.1
  have tasks (j : Fin i.1.2.1.length) := covers hz
    (fun k hI hn => ((job j).2.2.2 k hI hn).1)
  have op (t : Task i.1) := (job t.1).2.2.2 t.2
    (tasks t.1 t.2 (by rw [← len]; exact t.2.isLt.le)) (by rw [← len]; exact t.2.isLt)
  have unit (t : Task i.1) : taskLength i.1 t = 1 := by
    simpa only [opAt_fin, taskLength] using (op t).2.1
  have positive (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length := by
    rw [len]; exact (job j).1
  let σ (t : Task i.1) := w.2.1.getD t.1 0 + t.2.val
  let C (j : Fin i.1.2.1.length) := w.2.1.getD j 0 + count w j
  have arc (j j' : Fin i.1.2.1.length) (he : Arc i j j') : C j ≤ w.2.1.getD j' 0 :=
    (ha _ he).2.2
  have strict (j j' : Fin i.1.2.1.length) (he : Arc i j j') :
      w.2.1.getD j 0 < w.2.1.getD j' 0 := by
    have := arc j j' he
    have := (job j).1
    dsimp [C] at *
    omega
  have path (j j' : Fin i.1.2.1.length) (he : Relation.TransGen (Arc i) j j') :
      w.2.1.getD j 0 < w.2.1.getD j' 0 := by
    induction he with
    | single he => exact strict _ _ he
    | tail _ he ih => exact ih.trans (strict _ _ he)
  have budget : ∑ j, C j ≤ i.1.2.2 := by
    have step (r : ℕ) (hr : r ≤ i.1.2.1.length) :
        (∑ j ∈ Finset.range r, (w.2.1.getD j 0 + count w j)) ≤ total w r ∧
        (∑ j ∈ Finset.range r, (w.2.1.getD j 0 + count w j)) ≤ i.1.2.2 := by
      induction r with
      | zero => simp
      | succ r ih =>
        obtain ⟨hb, -⟩ := ih (by omega)
        obtain ⟨u, _, he, ht, hk⟩ := (job ⟨r, by omega⟩).2.2.1
        rw [Finset.sum_range_succ]
        have e := (Nat.add_le_add_right hb (w.2.1.getD r 0 + count w r)).trans_eq ht
        exact ⟨by simpa only [← he] using e, e.trans hk⟩
    have hb := (step _ le_rfl).2
    rw [← Fin.sum_univ_eq_sum_range] at hb
    exact hb
  constructor
  · refine ⟨⟨by omega, ?_, ?_, ?_, hK⟩, hm, ?_,
      fun a h => ⟨(ha a h).1, (ha a h).2.1⟩,
      fun a h b h' he => Prod.ext he ((hu a h b h').1 he),
      fun a h b h' he => Prod.ext ((hu a h b h').2 he) he,
      fun j he => (lt_irrefl _ (path j j he))⟩
    · intro row hr
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      exact List.ne_nil_of_length_pos (positive j)
    · intro row hr t ht
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      obtain ⟨k, rfl⟩ := List.get_of_mem ht
      have hp := (op ⟨j, k⟩).2.2
      rw [opAt_fin] at hp
      exact ⟨hp.1, by rw [hm]; exact hp.2.1⟩
    · intro row hr
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      rw [List.isChain_iff_getElem]
      intro k hk
      have h := (op ⟨j, ⟨k, by omega⟩⟩).2.2.2.2.1 (k + 1)
        (tasks j _ (by rw [← len]; omega)) (by rw [← len]; omega) rfl
      change (opAt i j k).2 ≠ (opAt i j (k + 1)).2 at h
      simpa only [opAt_fin i ⟨j, ⟨k, by omega⟩⟩,
        opAt_fin i ⟨j, ⟨k + 1, hk⟩⟩, List.get_eq_getElem] using h
    · intro row hr t ht
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      obtain ⟨k, rfl⟩ := List.get_of_mem ht
      exact unit ⟨j, k⟩
  · refine ⟨σ, ?_, ?_, ?_, ?_, C, ?_, budget⟩
    · intro t t' hp hs
      have he := (op t).2.2.2.2.2 t'.1 (jobs _ t'.1.isLt.le) t'.1.isLt
        t'.2 (tasks t'.1 _ (by rw [← len]; exact t'.2.isLt.le))
        (by rw [← len]; exact t'.2.isLt)
        (by simpa only [opAt_fin, taskProcessor] using hp) hs
      rcases t with ⟨j, k⟩
      rcases t' with ⟨j', k'⟩
      have hje : j = j' := Fin.ext he.1
      subst j'
      exact congrArg (Sigma.mk j) (Fin.ext he.2)
    · intro t t' _ ht
      rw [unit]
      exact ht
    · intro j k k' he
      rw [unit]
      dsimp [σ]
      omega
    · intro j j' he k k' hk hk'
      rw [unit]
      have := arc j j' he
      have := len j
      dsimp [σ, C] at *
      omega
    · intro j k hk
      rw [unit]
      have := len j
      dsimp [C, σ]
      omega

private theorem ofFn_entry {A : Type} {n : ℕ} (f : Fin n → A) (d : A)
    (j : ℕ) (hj : j < n) : (List.ofFn f).getD j d = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

private theorem valid_complete {x : List Bool} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 40 * (x.length + 1) ^ 2 ∧ Valid i w := by
  obtain ⟨⟨_, hne, hp, hchain, hK⟩, hm, hl, ha, htail, hhead, _⟩ := hw
  obtain ⟨σ, hinj, _, hstep, harc, C, hC, hsum⟩ := hf
  obtain ⟨p, a, he, hp', _⟩ := decoded_pair_parts hx
  obtain ⟨m, r, rfl, _, hr⟩ := decoded_pair_parts hp'
  obtain ⟨js, k, rfl, hjs, hk⟩ := decoded_pair_parts hr
  replace he := congrArg List.length he
  simp only [List.length_append, length_delimit] at he
  have hn : i.1.2.1.length ≤ x.length := (decoded_list_length_le hjs).trans (by omega)
  have hlen (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length ≤ x.length := by
    have hs := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hjs
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))).trans
      (hs.trans (by omega))
  have hbits : i.1.2.2.size ≤ x.length + 1 := by
    have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hk] at hb
    exact hb.trans (by omega)
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hl _ (List.get_mem _ _) _ (List.get_mem _ _)
  have pos (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_of_ne_nil (hne _ (List.get_mem _ j))
  let s (j : Fin i.1.2.1.length) := σ ⟨j, ⟨0, pos j⟩⟩
  have times (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
      σ ⟨j, k⟩ = s j + k.val := by
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      rw [hstep j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, unit, ih (by omega)]
      change s j + k + 1 = s j + (k + 1)
      omega
  have completion (j : Fin i.1.2.1.length) : C j = s j + (i.1.2.1.get j).length := by
    let last : Fin (i.1.2.1.get j).length := ⟨(i.1.2.1.get j).length - 1, by
      have := pos j
      omega⟩
    have he : last.val + 1 = (i.1.2.1.get j).length := by
      change (i.1.2.1.get j).length - 1 + 1 = (i.1.2.1.get j).length
      exact Nat.sub_add_cancel (pos j)
    rw [hC j last he, unit, times]
    omega
  have cb (j) : C j ≤ i.1.2.2 :=
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  let costs (j : ℕ) := (List.ofFn C).getD j 0
  let b (u : Fin (i.1.2.1.length + 1)) := ∑ j ∈ Finset.range u.val, costs j
  have bb (u : Fin (i.1.2.1.length + 1)) : b u ≤ i.1.2.2 := by
    apply le_trans (Finset.sum_le_sum_of_subset (f := costs)
      (Finset.range_mono (show u.val ≤ i.1.2.1.length by omega)))
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) hsum
    exact (ofFn_entry C 0 j j.isLt).le
  let w : Cert := (List.range (x.length + 1), List.ofFn s,
    List.ofFn (fun j : Fin i.1.2.1.length => (i.1.2.1.get j).length), List.ofFn b)
  have starts (j : Fin i.1.2.1.length) : w.2.1.getD j 0 = s j := ofFn_entry s 0 j j.isLt
  have counts (j : Fin i.1.2.1.length) : count w j = (i.1.2.1.get j).length :=
    ofFn_entry _ 0 j j.isLt
  have sums (u : Fin (i.1.2.1.length + 1)) : total w u = b u :=
    ofFn_entry _ 0 u u.isLt
  refine ⟨w, ?_, hm, hK, ⟨0, by simp [w], rfl⟩, ?_, ?_, ?_⟩
  · let d := (x.length + 1) * (2 * (x.length + 1) + 1)
    have bound {n : ℕ} (f : Fin n → ℕ) (hn' : n ≤ x.length + 1)
        (hf' : ∀ j, (f j).size ≤ x.length + 1) : (bitEncode (List.ofFn f)).length ≤ d := by
      apply (list_nat_encode_length_le _ (x.length + 1) ?_).trans
        (Nat.mul_le_mul_right _ (by simpa using hn'))
      intro a ha'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha'
      exact hf' j
    have hI := bounded_nat_list_encode_length_le (List.range (x.length + 1))
      (x.length + 1) (by simp) (fun _ h => List.mem_range.mp h)
    have hS := bound s (by omega) (fun j => (Nat.size_le_size
      (show s j ≤ i.1.2.2 by have := completion j; have := cb j; omega)).trans hbits)
    have hN := bounded_nat_list_encode_length_le
      (List.ofFn (fun j : Fin i.1.2.1.length => (i.1.2.1.get j).length))
      (x.length + 1) (by simp; omega) (by
        intro a ha'
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha'
        have := hlen j
        omega)
    have hB := bound b (by omega) (fun j => (Nat.size_le_size (bb j)).trans hbits)
    change _ ≤ d at hI hN
    calc
      _ ≤ 7 * d + 3 := by simp only [w, length_bitEncode_prod]; omega
      _ ≤ 40 * (x.length + 1) ^ 2 := by dsimp [d]; ring_nf; omega
  · intro j hj hjn
    let J : Fin i.1.2.1.length := ⟨j, hjn⟩
    change 0 < count w J ∧ _
    refine ⟨by rw [counts]; exact pos J, by rw [jobAt_fin i J, counts J],
      ⟨j + 1, ?_, rfl, ?_, ?_⟩, ?_⟩
    · simp only [w, List.mem_range]
      omega
    · rw [show total w j = b ⟨j, by omega⟩ from sums ⟨j, by omega⟩,
        show total w (j + 1) = b ⟨j + 1, by omega⟩ from sums ⟨j + 1, by omega⟩,
        starts J, counts J]
      simp only [b, Finset.sum_range_succ, costs, ofFn_entry C 0 j hjn, completion]
      rfl
    · exact (sums ⟨j + 1, by omega⟩).le.trans (bb _)
    intro k hk hkn
    rw [counts J] at hkn
    let t : Task i.1 := ⟨J, ⟨k, hkn⟩⟩
    have hproc := hp _ (List.get_mem _ J) _ (List.get_mem _ t.2)
    refine ⟨⟨k + 1, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [w, List.mem_range]
      have := hlen J
      omega
    · change (opAt i t.1 t.2).1 = 1
      rw [opAt_fin]
      exact unit t
    · rw [opAt_fin i t]
      exact hproc.1
    · rw [opAt_fin i t, ← hm]
      exact hproc.2
    · intro v hv hvn he
      rw [counts J] at hvn
      have hc := (List.isChain_iff_getElem.mp (hchain _ (List.get_mem _ J))) k (by omega)
      subst v
      rw [opAt_fin i ⟨J, ⟨k, hkn⟩⟩, opAt_fin i ⟨J, ⟨k + 1, hvn⟩⟩]
      exact hc
    · intro j' hj' hjn' k' hk' hkn' he ht
      let J' : Fin i.1.2.1.length := ⟨j', hjn'⟩
      rw [counts J'] at hkn'
      let t' : Task i.1 := ⟨J', ⟨k', hkn'⟩⟩
      have ep : taskProcessor i.1 t = taskProcessor i.1 t' := by
        rw [opAt_fin i t, opAt_fin i t'] at he
        exact he
      have et : σ t = σ t' := by
        rw [times, times]
        rw [starts J, starts J'] at ht
        exact ht
      have e := hinj t t' ep et
      exact ⟨congrArg (fun t : Task i.1 => t.1.val) e,
        congrArg (fun t : Task i.1 => t.2.val) e⟩
  · intro a he
    obtain ⟨ha₀, ha₁⟩ := ha a he
    let u : Fin i.1.2.1.length := ⟨a.1, ha₀⟩
    let v : Fin i.1.2.1.length := ⟨a.2, ha₁⟩
    refine ⟨ha₀, ha₁, ?_⟩
    let k : Fin (i.1.2.1.get u).length := ⟨(i.1.2.1.get u).length - 1, by
      have := pos u
      omega⟩
    have heq : k.val + 1 = (i.1.2.1.get u).length := by
      change (i.1.2.1.get u).length - 1 + 1 = (i.1.2.1.get u).length
      exact Nat.sub_add_cancel (pos u)
    have h := harc u v he k ⟨0, pos v⟩ heq rfl
    rw [unit, times, times] at h
    simp only [Nat.add_zero] at h
    change w.2.1.getD u 0 + count w u ≤ w.2.1.getD v 0
    rw [starts, counts, starts]
    omega
  · intro a ha' b hb'
    exact ⟨fun he => congrArg Prod.snd (htail a ha' b hb' he),
      fun he => congrArg Prod.fst (hhead a ha' b hb' he)⟩

/-- **TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitNoWaitJobShopChainsCompletionTime_mem_NP :
    twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hp) hn)) hp
  have hc : PolyDecodable Cert := polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod hl hl))
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i)
    hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) (fun x => ?_) validTester
    (fun _ _ => valid_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;>
      simp [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, hx]
  · obtain ⟨w, hb, hw⟩ := valid_complete hx hg.1 hg.2
    exact ⟨w, hw, by simpa using hb⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime
