/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn

/-!
# Two-processor flow shops with chain precedence constraints belong to NP

The first frame of the witness is a schedule for the ordinary flow shop, checked by
`FlowShopScheduling.Verification.check`. The remaining bits supply a rank for each job. Ranks
strictly increase along arcs even when all durations are zero: start times alone cannot certify
acyclicity. A missing entry in the decoded rank list gives rank zero, so the list need not
have exactly one entry per job. For completeness we use the number of strict predecessors
as the rank. With `N` input bits the schedule and ranks together take at most `18N² + 11N + 1` bits.

For each arc we compare the predecessor's completion time with the successor's first start,
and compare the arc with every other arc to rule out branching. All lookups use binary indices
into the original frames; no loop runs up to the numerical value of the deadline.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains

open MetaMathlibExt BitstringEncoding Computability
open FlowShopScheduling.Verification
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

/-! ### Checks on the decoded schedule, ranks and arcs -/

private abbrev Cert := List (List ℕ) × List ℕ

private def cell (rows : List (List ℕ)) (j p : ℕ) := (rows.getD j []).getD p 0

private abbrev Respected (jobs sched : List (List ℕ)) (r : List ℕ) (a : ℕ × ℕ) : Prop :=
  a.1 < jobs.length ∧ a.2 < jobs.length ∧ r.getD a.1 0 < r.getD a.2 0 ∧
    cell sched a.1 1 + cell jobs a.1 1 ≤ cell sched a.2 0

private abbrev Valid (i : TwoProcessorFlowShopChainsInstance) (c : Cert) : Prop :=
  i.1.1 = 2 ∧ (0 < i.1.1 ∧ 0 < i.1.2.2 ∧ outerD i.1.1 i.1.2.2 i.1.2.1 c.1 = true) ∧
  (∀ a ∈ i.2, ∀ b ∈ i.2, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b)) ∧
  ∀ a ∈ i.2, Respected i.1.2.1 c.1 c.2 a

-- Executable form of the same check for concrete bit strings.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode (α := TwoProcessorFlowShopChainsInstance) q.1 with
  | none => false
  | some i => (bitDecode (α := Cert) q.2).any fun c => decide (Valid i c)

private theorem testValid : Tests fun z : TwoProcessorFlowShopChainsInstance × Cert =>
    Valid z.1 z.2 := by
  have z := source (α := TwoProcessorFlowShopChainsInstance × Cert)
  have jobs := z.left.left.right.left
  have arcs := z.left.right
  have sched := z.right.left
  have ranks := z.right.right
  unfold Valid
  refine (z.left.left.left.eq (fixed 2)).both (Tests.both ?_ ((arcs.all (arcs.up.all ?_)).both
    (arcs.all ?_)))
  · obtain ⟨_, hi, ei⟩ := z.left.left
    obtain ⟨_, hs, es⟩ := sched
    refine ⟨_, (polyPair hi hs).comp isPolyTime_check, ?_⟩
    rintro w ⟨⟨⟨m, jobs, D⟩, arcs⟩, s, r⟩ hw
    simp [Function.comp_apply, check_iff, dec2, ei _ _ hw, es _ _ hw]
  · have p := source (α := ((TwoProcessorFlowShopChainsInstance × Cert) × ℕ × ℕ) × ℕ × ℕ)
    have ht := p.left.right.left.eq p.right.left
    have hh := p.left.right.right.eq p.right.right
    simp only [Prod.ext_iff]
    exact (ht.imp (ht.both hh)).both (hh.imp (ht.both hh))
  · have a := (source (α := (TwoProcessorFlowShopChainsInstance × Cert) × ℕ × ℕ)).right
    have start := sched.up.getD a.left []
    have dur := jobs.up.getD a.left []
    have next := sched.up.getD a.right []
    exact (a.left.ltLen jobs.up).both ((a.right.ltLen jobs.up).both
      (((ranks.up.getD a.left 0).lt (ranks.up.getD a.right 0)).both
        (((start.getD (fixed 1) 0).add (dur.getD (fixed 1) 0)).le (next.getD (fixed 0) 0))))

/-! ### Acyclicity -/

private theorem ranks_exist (i : TwoProcessorFlowShopChainsInstance)
    (h : ∀ j, ¬ Relation.TransGen (Arc i) j j) :
    ∃ r : Fin i.1.2.1.length → ℕ, (∀ j, r j < i.1.2.1.length) ∧
      ∀ j k, Arc i j k → r j < r k := by
  classical
  let pred (j : Fin i.1.2.1.length) := Finset.univ.filter fun k => Relation.TransGen (Arc i) k j
  have notMem : ∀ j, j ∉ pred j := fun j => by simp [pred, h j]
  refine ⟨fun j => (pred j).card, fun j => ?_, fun j k hjk => ?_⟩
  · simpa using Finset.card_lt_univ_of_notMem (notMem j)
  · apply Finset.card_lt_card
    have sub : pred j ⊆ pred k := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.tail hjk⟩
    exact (Finset.ssubset_iff_of_subset sub).mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single hjk⟩, notMem j⟩

/-! ### Recovering a schedule -/

private theorem sound {i : TwoProcessorFlowShopChainsInstance} {c : Cert} (hv : Valid i c) :
    WellFormed i ∧ TwoProcessorFlowShopChainsFeasible i := by
  obtain ⟨⟨m, jobs, D⟩, es⟩ := i
  obtain ⟨s, r⟩ := c
  obtain ⟨rfl, ⟨-, hd, ho⟩, hu, ha⟩ := hv
  obtain ⟨-, hl, hp⟩ := (outerD_iff ..).mp ho
  have row := fun j hj => (localD_iff ..).mp (hl j hj)
  let i : TwoProcessorFlowShopChainsInstance := ((2, jobs, D), es)
  have inc {j k : Fin jobs.length} (h : Relation.TransGen (Arc i) j k) :
      r.getD j 0 < r.getD k 0 := by
    induction h with
    | single h => exact (ha _ h).2.2.1
    | tail _ h ih => exact ih.trans (ha _ h).2.2.1
  refine ⟨⟨⟨Nat.two_pos, ?_, hd⟩, rfl, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩,
    fun a h b g => (hu a h b g).1, fun a h b g => (hu a h b g).2,
    fun j h => (lt_irrefl _ (inc h))⟩, fun p j => cell s j p, ?_, ?_, ?_, ?_⟩
  · intro job hj
    obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hj
    simpa only [List.getD_eq_getElem _ _ hj'] using (row j hj').1
  · exact fun p j => (row _ j.isLt).2.2.1 p p.isLt
  · intro p j k hjk
    have sep (a b : Fin jobs.length) (hab : a < b) :=
      ((pairD_iff ..).mp (hp a b hab b.isLt)).2.2.2 p (by rw [(row a a.isLt).1]; exact p.isLt)
    rcases lt_or_gt_of_ne hjk with h | h
    · exact sep j k h
    · exact (sep k j h).symm
  · exact fun p h j => (row _ j.isLt).2.2.2.1 p h
  · intro j k h p q hlast hfirst
    change p.val + 1 = 2 at hlast
    change cell s j p + cell jobs j p ≤ cell s k q
    rw [show p.val = 1 by omega, hfirst]
    exact (ha _ h).2.2.2

/-! ### Constructing a short witness -/

private def times {n : ℕ} (σ : Fin 2 → Fin n → ℕ) : List (List ℕ) :=
  List.ofFn fun j => [σ 0 j, σ 1 j]

private theorem times_cell {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n) (p : Fin 2) :
    cell (times σ) j p = σ p j := by
  fin_cases p <;> simp [cell, times, j.isLt]

private theorem schedule_ok {jobs : List (List ℕ)} {D : ℕ} (σ : Fin 2 → Fin jobs.length → ℕ)
    (hl : ∀ row ∈ jobs, row.length = 2)
    (hd : ∀ p j, σ p j + cell jobs j p ≤ D)
    (hs : ∀ p j k, j ≠ k → σ p j + cell jobs j p ≤ σ p k ∨ σ p k + cell jobs k p ≤ σ p j)
    (hp : ∀ j, σ 0 j + cell jobs j 0 ≤ σ 1 j) : outerD 2 D jobs (times σ) = true := by
  have hj (j : Fin jobs.length) : (jobs.getD j []).length = 2 := by
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact hl _ (List.getElem_mem _)
  have ht (j : Fin jobs.length) : ((times σ).getD j []).length = 2 := by simp [times, j.isLt]
  rw [outerD_iff]
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · intro j h
    let a : Fin jobs.length := ⟨j, h⟩
    rw [localD_iff]
    refine ⟨hj a, ht a, fun p h' => ?_, fun p h' => ?_, by simp⟩
    · have := hd ⟨p, h'⟩ a
      rw [← times_cell σ a ⟨p, h'⟩] at this
      exact this
    · have := hp a
      rw [← times_cell σ a 0, ← times_cell σ a 1] at this
      rw [show p = 0 by omega]
      exact this
  · intro j k hjk hk
    let a : Fin jobs.length := ⟨j, hjk.trans hk⟩
    let b : Fin jobs.length := ⟨k, hk⟩
    rw [pairD_iff, hj a]
    refine ⟨ht a, hj b, ht b, fun p h => ?_⟩
    have := hs ⟨p, h⟩ a b (ne_of_lt (show a < b from hjk))
    rw [← times_cell σ a ⟨p, h⟩, ← times_cell σ b ⟨p, h⟩] at this
    exact this

private theorem times_length {n N : ℕ} (σ : Fin 2 → Fin n → ℕ) (hn : n ≤ N)
    (h : ∀ p j, (σ p j).size ≤ N) : (bitEncode (times σ)).length ≤ N * (8 * N + 5) := by
  refine (length_bitEncode_list_le (l := times σ) (m := 2 * (2 * N + 1)) ?_).trans
    (Nat.mul_le_mul (by simpa [times]) (by omega))
  intro row hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  exact list_nat_encode_length_le [σ 0 j, σ 1 j] N (by simp [h])

private theorem input_bounds {x : List Bool} {i : TwoProcessorFlowShopChainsInstance}
    (hx : bitDecode x = some i) : i.1.2.1.length ≤ x.length ∧ i.1.2.2.size ≤ x.length := by
  obtain ⟨p, e, rfl, hp, -⟩ := decoded_pair_parts hx
  refine ⟨(decoded_middle_list_length_le hp).trans ?_, ?_⟩
  · rw [List.length_append, length_delimit]
    omega
  obtain ⟨m, rest, rfl, -, hr⟩ := decoded_pair_parts hp
  obtain ⟨jobs, d, rfl, -, hd⟩ := decoded_pair_parts hr
  have hd' : decodeNat d = i.1.2.2 := Option.some.inj hd
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    hd'] at hb
  simp only [List.length_append, length_delimit]
  omega

private theorem complete {x : List Bool} {i : TwoProcessorFlowShopChainsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TwoProcessorFlowShopChainsFeasible i) :
    ∃ c, Valid i c ∧ (bitEncode c).length ≤ 18 * x.length ^ 2 + 11 * x.length + 1 := by
  obtain ⟨⟨m, jobs, D⟩, es⟩ := i
  have hm : m = 2 := hw.2.1
  subst m
  obtain ⟨hn, hD⟩ := input_bounds hx
  obtain ⟨r, hr, inc⟩ := ranks_exist _ hw.2.2.2.2.2
  obtain ⟨⟨-, hl, hd⟩, -, hb, ht, hh, -⟩ := hw
  obtain ⟨σ, hfinish, hsep, horder, harc⟩ := hf
  refine ⟨(times σ, List.ofFn r), ?_, ?_⟩
  · have hs := schedule_ok σ hl hfinish hsep (horder (0 : Fin 2) Nat.one_lt_two)
    refine ⟨rfl, ⟨Nat.two_pos, hd, hs⟩, fun a ha b hb => ⟨ht a ha b hb, hh a ha b hb⟩, ?_⟩
    intro a ha
    obtain ⟨hj, hk⟩ := hb a ha
    let j : Fin jobs.length := ⟨a.1, hj⟩
    let k : Fin jobs.length := ⟨a.2, hk⟩
    refine ⟨hj, hk, ?_, ?_⟩
    · simpa [j, k, hj, hk] using inc j k ha
    · change cell (times σ) j (1 : Fin 2) + cell jobs j 1 ≤ cell (times σ) k (0 : Fin 2)
      rw [times_cell, times_cell]
      exact harc j k ha (1 : Fin 2) (0 : Fin 2) rfl rfl
  · have hs := times_length σ hn fun p j =>
      (Nat.size_le_size ((Nat.le_add_right _ _).trans (hfinish p j))).trans hD
    have hrank := bounded_nat_list_encode_length_le (List.ofFn r) x.length
      (by rw [List.length_ofFn]; exact hn) (by
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (hr j).trans_le hn)
    rw [length_bitEncode_prod]
    dsimp only
    nlinarith

/-- **TWO-PROCESSOR FLOW-SHOP SCHEDULING WITH CHAIN PRECEDENCE CONSTRAINTS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorFlowShopChains_mem_NP :
    twoProcessorFlowShopChainsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hr := polyDecodable_list hn
  have hs := polyDecodable_list hr
  have hi : PolyDecodable TwoProcessorFlowShopChainsInstance :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod hs hn))
      (polyDecodable_list (polyDecodable_prod hn hn))
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ TwoProcessorFlowShopChainsFeasible i)
    hi (polyDecodable_prod hs hr)
    (Polynomial.C 18 * Polynomial.X ^ 2 + Polynomial.C 11 * Polynomial.X + 1)
    (fun x => ?_) testValid (fun _ _ => sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := TwoProcessorFlowShopChainsInstance) x <;>
      simp [twoProcessorFlowShopChainsDec, hx]
  · simpa using complete hx h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains
