/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP

An instance `(w, chains, K)` has `n = w.length` jobs with weights `w_i`, chain arcs `chains`, and
total weighted completion time bound `K`. Deleting any idle unit of time and shifting all later
jobs one unit earlier preserves feasibility without increasing any completion time, so every
feasible instance admits a no-wait schedule with `S j + 3 ≤ 3 * n` for every job `j`
(`exists_bounded_schedule`).

A certificate lists one entry `((j, s, c), (t₀, t₁, t₂), (tot, M))` per job `j = 0, …, n - 1`:
`s = S j` is the job start time, `c = s + 3` its completion time, `t₀, t₁, t₂` its start times on
the three machines, `M` the `c` running totals obtained by adding `w_j` repeatedly starting from
the total before job `j`, and `tot` the total after job `j`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance
  (acyclicity of `chains` follows from the schedule and the endpoint bounds, while distinctness of
  the arc sources and targets implies both `chains.Nodup` and the chain out-degree and in-degree
  bounds). Conversely, every well-formed feasible instance passes the certificate built from a
  compressed schedule (`certificateOf`), whose encoding has at most `200 * (|x| + 1) ^ 3` bits
  (`length_certificate_le`).
* `verify`: the check on bit strings, composed from `Cslib.Complexity.PolynomialEncoding.FrameLoop`,
  the multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on projected
  canonical endpoint codes (adapted from `CSLibExt.Complexity.NPComplete.BanksWinnerMemNP`), and
  the binary addition test via `Cslib.Complexity.Karp.SSVerify.ssCheck` (adapted from
  `CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`).
* `o3UnitChainsNoWaitWeightedCompletion_mem_NP`: NO-WAIT OPEN SHOP
  `O3|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open F3UnitChainsLateJobs (ChainsWellFormed)
open O3UnitChainsNoWaitLateJobs (IsNoWaitSchedule)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- A certificate entry `((j, s, c), (t₀, t₁, t₂), (tot, M))` for job `j`: start time `s`,
completion time `c = s + 3`, machine start times `t₀, t₁, t₂`, cumulative weighted completion time
`tot` after job `j`, and the `c` partial sums `M` accumulating `c * w_j`. -/
private abbrev Entry := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × List ℕ)

/-- A certificate: one entry per job, ordered by job index `0, …, n - 1`. -/
private abbrev Certificate := List Entry

private def defaultEntry : Entry := ((0, 0, 0), (0, 0, 0), (0, []))

private abbrev eJob (e : Entry) : ℕ := e.1.1
private abbrev eStart (e : Entry) : ℕ := e.1.2.1
private abbrev eComp (e : Entry) : ℕ := e.1.2.2
private abbrev eM0 (e : Entry) : ℕ := e.2.1.1
private abbrev eM1 (e : Entry) : ℕ := e.2.1.2.1
private abbrev eM2 (e : Entry) : ℕ := e.2.1.2.2
private abbrev eTot (e : Entry) : ℕ := e.2.2.1
private abbrev eSteps (e : Entry) : List ℕ := e.2.2.2

/-- Local check for one entry `e` paired with job weight `wj`: `c = s + 3`, the three machine
start times are pairwise distinct in `[s, c)`, and `M` has length `c` with each consecutive step
adding `wj`, ending at `tot`. -/
private def entryOk (e : Entry) (wj : ℕ) : Bool :=
  decide (eStart e + 3 = eComp e) &&
    !decide (eM0 e < eStart e) && decide (eM0 e < eComp e) &&
    !decide (eM1 e < eStart e) && decide (eM1 e < eComp e) &&
    !decide (eM2 e < eStart e) && decide (eM2 e < eComp e) &&
    !decide (eM0 e = eM1 e) && !decide (eM0 e = eM2 e) && !decide (eM1 e = eM2 e) &&
    decide ((eSteps e).length = eComp e) &&
    (decide ((eSteps e).length = ((eSteps e).tail ++ [eTot e]).length) &&
      ((eSteps e).zip ((eSteps e).tail ++ [eTot e])).all fun p => decide (p.1 + wj = p.2))

/-- First entry check: job `0`, starting running total `0`. -/
private def headOk (e : Entry) : Bool :=
  decide (eJob e = 0) && decide ((eSteps e).headD 0 = 0)

/-- Consecutive entry check: consecutive job indices and linked running totals. -/
private def stepOk (p q : Entry) : Bool :=
  decide (eJob p + 1 = eJob q) && decide (eTot p = (eSteps q).headD 0)

/-- Last entry check: final total at most `K`. -/
private def lastOk (K : ℕ) (e : Entry) : Bool :=
  !decide (K < eTot e)

/-- One link in the padded sequence `(none :: C.map some)` vs `(C.map some ++ [none])`. -/
private def chainStep (K : ℕ) : Option Entry → Option Entry → Bool
  | none, none => true
  | none, some q => headOk q
  | some p, none => lastOk K p
  | some p, some q => stepOk p q

/-- Chain check linking indices and running totals across `C`. -/
private def chainOk (K : ℕ) (C : Certificate) : Bool :=
  ((none :: C.map some).zip (C.map some ++ [none])).all fun pq => chainStep K pq.1 pq.2

/-- Two entries for different jobs use pairwise distinct start times on each machine. -/
private def distinctMachines (p q : Entry) : Bool :=
  decide (eJob p = eJob q) ||
    (!decide (eM0 p = eM0 q) && !decide (eM1 p = eM1 q) && !decide (eM2 p = eM2 q))

/-- The check of a certificate against a decoded instance. -/
private def check (i : F3UnitChainsWeightedCompletionInstance) (C : Certificate) : Bool :=
  decide (i.2.1.map Prod.fst).Nodup &&
    decide (i.2.1.map Prod.snd).Nodup &&
    i.2.1.all (fun a => decide (a.1 < i.1.length) && decide (a.2 < i.1.length)) &&
    (decide (C.length = i.1.length) && (C.zip i.1).all fun p => entryOk p.1 p.2) &&
    chainOk i.2.2 C &&
    C.all (fun p => C.all (distinctMachines p)) &&
    i.2.1.all fun a =>
      !decide (eStart (C.getD a.2 defaultEntry) < eComp (C.getD a.1 defaultEntry))

/-! ### Soundness of the decoded check -/

/-- Along a nonempty list `M` whose consecutive steps add `wj` ending at `tot`, the final value
`tot` equals `M.headD 0 + M.length * wj`. -/
private theorem steps_sum : ∀ (M : List ℕ) (wj tot : ℕ), M ≠ [] →
    ((M.zip (M.tail ++ [tot])).all fun p => decide (p.1 + wj = p.2)) = true →
    tot = M.headD 0 + M.length * wj
  | [], _, _, hne, _ => absurd rfl hne
  | [m], wj, tot, _, h => by
    simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h
    simp only [List.headD_cons, List.length_singleton, one_mul]
    omega
  | m₀ :: m₁ :: ms, wj, tot, _, h => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := steps_sum (m₁ :: ms) wj tot (List.cons_ne_nil _ _) h.2
    simp only [List.headD_cons, List.length_cons] at ih ⊢
    rw [Nat.add_mul, one_mul]
    omega

/-- Reading `chainOk K C = true` at the head, interior steps, and tail of a nonempty `C`. -/
private theorem chainOk_spec {K : ℕ} {C : Certificate} (h : chainOk K C = true) :
    (∀ h0 : 0 < C.length, headOk C[0] = true) ∧
      (∀ r (hr : r + 1 < C.length), stepOk C[r] C[r + 1] = true) ∧
      (∀ h0 : 0 < C.length, lastOk K C[C.length - 1] = true) := by
  have hall := List.all_eq_true.mp h
  have hlen : ((none :: C.map some).zip (C.map some ++ [none])).length = C.length + 1 := by
    simp
  refine ⟨fun h0 => ?_, fun r hr => ?_, fun h0 => ?_⟩
  · have hmem := hall _ (List.getElem_mem (n := 0) (by omega))
    rw [List.getElem_zip] at hmem
    have hl : (none :: C.map some)[0]'(by simp) = none := rfl
    have hr' : (C.map some ++ [none])[0]'(by simp) = some C[0] := by
      rw [List.getElem_append_left (by simp [h0])]
      simp
    simpa [hl, hr', chainStep] using hmem
  · have hmem := hall _ (List.getElem_mem (n := r + 1) (by omega))
    rw [List.getElem_zip] at hmem
    have hl : (none :: C.map some)[r + 1]'(by simp; omega) = some C[r] := by simp
    have hr' : (C.map some ++ [none])[r + 1]'(by simp; omega) = some C[r + 1] := by
      rw [List.getElem_append_left (by simp; omega)]
      simp
    simpa [hl, hr', chainStep] using hmem
  · have hmem := hall _ (List.getElem_mem (n := C.length) (by omega))
    rw [List.getElem_zip] at hmem
    have hl : (none :: C.map some)[C.length]'(by simp) = some C[C.length - 1] := by
      cases C with
      | nil => simp at h0
      | cons e rest =>
        simp only [List.length_cons, List.getElem_cons_succ, List.getElem_map, Nat.add_sub_cancel]
    have hr' : (C.map some ++ [none])[C.length]'(by simp) = none := by
      rw [List.getElem_append_right (by simp)]
      simp
    simpa [hl, hr', chainStep] using hmem

/-- Soundness: a passing certificate witnesses well-formedness and feasibility. -/
private theorem check_sound {i : F3UnitChainsWeightedCompletionInstance} {C : Certificate}
    (h : check i C = true) :
    WellFormed i ∧ O3UnitChainsNoWaitWeightedCompletionFeasible i := by
  obtain ⟨w, chains, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hfst, hsnd, hbounds, hlen, hentries, hchain, hdist, hprec⟩ := h
  have hbounds' : ∀ a ∈ chains, a.1 < w.length ∧ a.2 < w.length := fun a ha => by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hbounds a ha
  have hent : ∀ r (hr : r < w.length), entryOk (C[r]'(by omega)) (w[r]'hr) = true := by
    intro r hr
    have hzip : r < (C.zip w).length := by simp [hlen, hr]
    have hmem := List.all_eq_true.mp hentries _ (List.getElem_mem hzip)
    simpa [List.getElem_zip] using hmem
  obtain ⟨hhead, hstep, hlast⟩ := chainOk_spec hchain
  -- Every entry `r` carries job index `r`.
  have hjob : ∀ r (hr : r < w.length), eJob (C[r]'(by omega)) = r := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hh := hhead (by omega)
      simp only [headOk, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hh.1
    | succ r ih =>
      intro hr
      have hs := hstep r (by omega)
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [← hs.1, ih (by omega)]
  -- Local facts for each entry `r`.
  have hcomp : ∀ r (hr : r < w.length), eStart (C[r]'(by omega)) + 3 = eComp (C[r]'(by omega)) :=
    fun r hr => by
      have he := hent r hr
      simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1.1.1.1.1.1.1.1.1.1.1
  have htot_step : ∀ r (hr : r < w.length),
      eTot (C[r]'(by omega)) =
        (eSteps (C[r]'(by omega))).headD 0 + w[r] * (eStart (C[r]'(by omega)) + 3) := by
    intro r hr
    have he := hent r hr
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at he
    have hc := he.1.1.1.1.1.1.1.1.1.1.1
    have hmlen := he.1.2
    have hsteps := he.2.2
    have hne : eSteps (C[r]'(by omega)) ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hmlen
      omega
    have hsum := steps_sum _ _ _ hne hsteps
    rw [hmlen, ← hc, Nat.mul_comm] at hsum
    exact hsum
  -- Cumulative total at entry `r` equals the partial sum up to `r`.
  have htot_eq : ∀ r (hr : r < w.length),
      eTot (C[r]'(by omega)) =
        ∑ j : Fin (r + 1), w[j.1]'(by omega) * (eStart (C[j.1]'(by omega)) + 3) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hh := hhead (by omega)
      simp only [headOk, Bool.and_eq_true, decide_eq_true_eq] at hh
      rw [htot_step 0 hr, hh.2, Nat.zero_add, Fin.sum_univ_one]
      rfl
    | succ r ih =>
      intro hr
      have hs := hstep r (by omega)
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hs
      symm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega), htot_step (r + 1) hr, ← hs.2]
  -- Define the schedule `(S, σ)`.
  let S : Fin w.length → ℕ := fun j => eStart (C[j.1]'(by omega))
  let σ : Fin 3 → Fin w.length → ℕ := fun k j =>
    match k with
    | ⟨0, _⟩ => eM0 (C[j.1]'(by omega))
    | ⟨1, _⟩ => eM1 (C[j.1]'(by omega))
    | ⟨2, _⟩ => eM2 (C[j.1]'(by omega))
  -- Precedence on start times: `(a, b) ∈ chains → S a + 3 ≤ S b`.
  have hprecS : ∀ a b : Fin w.length, ((a : ℕ), (b : ℕ)) ∈ chains → S a + 3 ≤ S b := by
    intro a b hab
    have hp := List.all_eq_true.mp hprec (a.1, b.1) hab
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hp
    have hc := hcomp a.1 a.isLt
    change eStart (C[a.1]'(by omega)) + 3 ≤ eStart (C[b.1]'(by omega))
    omega
  -- No-wait bounds on `σ`.
  have hnw : ∀ (k : Fin 3) (j : Fin w.length), S j ≤ σ k j ∧ σ k j < S j + 3 := by
    intro k j
    have he := hent j.1 j.isLt
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt] at he
    have hc := he.1.1.1.1.1.1.1.1.1.1.1
    fin_cases k
    · exact ⟨he.1.1.1.1.1.1.1.1.1.1.2, by dsimp [S, σ]; omega⟩
    · exact ⟨he.1.1.1.1.1.1.1.1.2, by dsimp [S, σ]; omega⟩
    · exact ⟨he.1.1.1.1.1.1.2, by dsimp [S, σ]; omega⟩
  -- Schedule validity.
  have hsched : IsNoWaitSchedule 3 w.length chains S σ := by
    refine ⟨⟨?_, ?_, ?_⟩, hnw⟩
    · intro k j₁ j₂ heq
      by_contra hne
      have hm₁ : C[j₁.1]'(by omega) ∈ C := List.getElem_mem (h := by omega)
      have hm₂ : C[j₂.1]'(by omega) ∈ C := List.getElem_mem (h := by omega)
      have hd := List.all_eq_true.mp (List.all_eq_true.mp hdist _ hm₁) _ hm₂
      simp only [distinctMachines, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hd
      rcases hd with hjeq | ⟨⟨h0, h1⟩, h2⟩
      · rw [hjob j₁.1 j₁.isLt, hjob j₂.1 j₂.isLt] at hjeq
        exact hne (Fin.ext hjeq)
      · fin_cases k
        · exact h0 heq
        · exact h1 heq
        · exact h2 heq
    · intro j k₁ k₂ heq
      have he := hent j.1 j.isLt
      simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at he
      have h01 := he.1.1.1.1.2
      have h02 := he.1.1.1.2
      have h12 := he.1.1.2
      fin_cases k₁ <;> fin_cases k₂ <;> first
        | rfl
        | exact absurd heq h01
        | exact absurd heq.symm h01
        | exact absurd heq h02
        | exact absurd heq.symm h02
        | exact absurd heq h12
        | exact absurd heq.symm h12
    · intro a b hab k k'
      have hp := hprecS a b hab
      have h1 := (hnw k a).2
      have h2 := (hnw k' b).1
      omega
  -- Acyclicity follows from `hprecS` and `hbounds'`.
  have hacyc : ∀ u, ¬ Relation.TransGen (fun x y => (x, y) ∈ chains) u u := by
    have hlt : ∀ u v, Relation.TransGen (fun x y => (x, y) ∈ chains) u v →
        ∃ (hu : u < w.length) (hv : v < w.length), S ⟨u, hu⟩ < S ⟨v, hv⟩ := by
      intro u v huv
      induction huv with
      | @single b h =>
        obtain ⟨hu, hb⟩ := hbounds' _ h
        exact ⟨hu, hb, by have := hprecS ⟨u, hu⟩ ⟨b, hb⟩ h; omega⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hu, hb, hlt₁⟩ := ih
        obtain ⟨hb', hc⟩ := hbounds' _ hbc
        have hlt₂ : S ⟨b, hb⟩ < S ⟨c, hc⟩ := by
          have := hprecS ⟨b, hb⟩ ⟨c, hc⟩ hbc
          omega
        exact ⟨hu, hc, hlt₁.trans hlt₂⟩
    intro u huu
    obtain ⟨hu, _, hlt'⟩ := hlt u u huu
    exact lt_irrefl _ hlt'
  -- Well-formedness.
  have hwf : WellFormed (w, chains, K) :=
    ⟨List.Nodup.of_map Prod.fst hfst, hbounds',
      fun a ha b hb hab => List.inj_on_of_nodup_map hfst ha hb hab,
      fun a ha b hb hab => List.inj_on_of_nodup_map hsnd ha hb hab,
      hacyc⟩
  -- Weighted completion time bound.
  have hobj : ∑ j : Fin w.length, w.get j * (S j + 3) ≤ K := by
    by_cases hn : w.length = 0
    · have : IsEmpty (Fin w.length) := by rw [hn]; infer_instance
      simp
    · set m := w.length - 1
      have hm : w.length = m + 1 := by omega
      have hlast' := hlast (by omega)
      simp only [lastOk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hlast'
      have heq := htot_eq m (by omega)
      have hidx : C.length - 1 = m := by omega
      simp only [hidx] at hlast'
      have hsum : (∑ j : Fin w.length, w.get j * (S j + 3)) =
          ∑ j : Fin (m + 1), w[j.1]'(by omega) * (eStart (C[j.1]'(by omega)) + 3) := by
        refine Finset.sum_equiv (finCongr hm) (by simp) fun j _ => ?_
        rfl
      rw [hsum, ← heq]
      exact hlast'
  exact ⟨hwf, S, σ, hsched, hobj⟩

/-! ### Schedule compression and completeness -/

/-- Three pairwise distinct naturals in `[s, s + 3)` hit both `s` and `s + 2`. -/
private theorem fin3_hits_endpoints {f : Fin 3 → ℕ} {s : ℕ}
    (hinj : Function.Injective f) (hb : ∀ k, s ≤ f k ∧ f k < s + 3) :
    (∃ k, f k = s) ∧ (∃ k, f k = s + 2) := by
  have h01 : f 0 ≠ f 1 := hinj.ne (by decide)
  have h02 : f 0 ≠ f 2 := hinj.ne (by decide)
  have h12 : f 1 ≠ f 2 := hinj.ne (by decide)
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
  constructor
  · by_cases h0 : f 0 = s
    · exact ⟨0, h0⟩
    · by_cases h1 : f 1 = s
      · exact ⟨1, h1⟩
      · exact ⟨2, by omega⟩
  · by_cases h0 : f 0 = s + 2
    · exact ⟨0, h0⟩
    · by_cases h1 : f 1 = s + 2
      · exact ⟨1, h1⟩
      · exact ⟨2, by omega⟩

/-- In a no-wait schedule on 3 machines, every chain arc `(i, j)` satisfies `S i + 3 ≤ S j`. -/
private theorem noWait_prec_le {n : ℕ} {chains : List (ℕ × ℕ)} {S : Fin n → ℕ}
    {σ : Fin 3 → Fin n → ℕ} (h : IsNoWaitSchedule 3 n chains S σ)
    {a b : Fin n} (hab : ((a : ℕ), (b : ℕ)) ∈ chains) : S a + 3 ≤ S b := by
  obtain ⟨-, k, hk⟩ := fin3_hits_endpoints (h.1.2.1 a) (fun k => h.2 k a)
  obtain ⟨⟨k', hk'⟩, -⟩ := fin3_hits_endpoints (h.1.2.1 b) (fun k => h.2 k b)
  have hp := h.1.2.2 a b hab k k'
  omega

/-- Compressing idle slots yields a feasible no-wait schedule with every job completing by time
`3 * n`. -/
private theorem exists_bounded_schedule {w : List ℕ} {chains : List (ℕ × ℕ)} {K : ℕ}
    (hf : O3UnitChainsNoWaitWeightedCompletionFeasible (w, chains, K)) :
    ∃ (S : Fin w.length → ℕ) (σ : Fin 3 → Fin w.length → ℕ),
      IsNoWaitSchedule 3 w.length chains S σ ∧
        ∑ j, w.get j * (S j + 3) ≤ K ∧ ∀ j, S j + 3 ≤ 3 * w.length := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ (S : Fin w.length → ℕ) (σ : Fin 3 → Fin w.length → ℕ),
      IsNoWaitSchedule 3 w.length chains S σ ∧
        ∑ j, w.get j * (S j + 3) ≤ K ∧ ∑ j, S j = m
  have hex : ∃ m, P m := by
    obtain ⟨S, σ, hS, hK⟩ := hf
    exact ⟨∑ j, S j, S, σ, hS, hK, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨S, σ, hS, hK, hsum⟩ := Nat.find_spec hex
  have hmin : ∀ m < m₀, ¬ P m := fun m hm => Nat.find_min hex hm
  refine ⟨S, σ, hS, hK, fun j₀ => ?_⟩
  -- Every slot `t < S j₀` is occupied by some job `j ≠ j₀`.
  have hocc : ∀ t < S j₀, ∃ j : Fin w.length, j ≠ j₀ ∧ S j ≤ t ∧ t < S j + 3 := by
    intro t ht
    by_contra hno
    push Not at hno
    -- No job covers `t`: every job either completes by `t` (`S j + 3 ≤ t`) or starts after `t`.
    have hsplit : ∀ j : Fin w.length, S j + 3 ≤ t ∨ t < S j := by
      intro j
      by_cases hje : j = j₀
      · right; rw [hje]; exact ht
      · by_cases hle : S j ≤ t
        · left; exact hno j hje hle
        · right; omega
    let S' : Fin w.length → ℕ := fun j => if t < S j then S j - 1 else S j
    let σ' : Fin 3 → Fin w.length → ℕ := fun k j => if t < S j then σ k j - 1 else σ k j
    have hS'le : ∀ j, S' j ≤ S j := fun j => by dsimp [S']; split_ifs <;> omega
    have hnw' : ∀ k j, S' j ≤ σ' k j ∧ σ' k j < S' j + 3 := by
      intro k j
      have hb := hS.2 k j
      dsimp [S', σ']
      split_ifs <;> omega
    have hsched' : IsNoWaitSchedule 3 w.length chains S' σ' := by
      refine ⟨⟨?_, ?_, ?_⟩, hnw'⟩
      · intro k j₁ j₂ heq
        dsimp [σ'] at heq
        have hb₁ := hS.2 k j₁; have hb₂ := hS.2 k j₂
        rcases hsplit j₁ with h₁ | h₁ <;> rcases hsplit j₂ with h₂ | h₂
        · simp only [show ¬ t < S j₁ by omega, show ¬ t < S j₂ by omega, ↓reduceIte] at heq
          exact hS.1.1 k heq
        · simp only [show ¬ t < S j₁ by omega, h₂, ↓reduceIte] at heq
          omega
        · simp only [h₁, show ¬ t < S j₂ by omega, ↓reduceIte] at heq
          omega
        · simp only [h₁, h₂, ↓reduceIte] at heq
          exact hS.1.1 k (by omega)
      · intro j k₁ k₂ heq
        dsimp [σ'] at heq
        have hb₁ := hS.2 k₁ j; have hb₂ := hS.2 k₂ j
        split_ifs at heq with hlt
        · have hσeq : σ k₁ j = σ k₂ j := by omega
          exact hS.1.2.1 j hσeq
        · exact hS.1.2.1 j heq
      · intro a b hab k k'
        have hp := hS.1.2.2 a b hab k k'
        have hba := hS.2 k a; have hbb := hS.2 k' b
        dsimp [σ']
        rcases hsplit a with ha | ha <;> rcases hsplit b with hb | hb
        · simp only [show ¬ t < S a by omega, show ¬ t < S b by omega, ↓reduceIte]
          exact hp
        · simp only [show ¬ t < S a by omega, hb, ↓reduceIte]
          omega
        · omega
        · simp only [ha, hb, ↓reduceIte]
          omega
    have hK' : ∑ j, w.get j * (S' j + 3) ≤ K :=
      (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (by have := hS'le j; omega)).trans hK
    have hlt_sum : ∑ j, S' j < m₀ := by
      change ∑ j, S' j < Nat.find hex
      rw [← hsum]
      refine Finset.sum_lt_sum (fun j _ => hS'le j) ⟨j₀, Finset.mem_univ _, ?_⟩
      dsimp [S']
      simp [ht]
      omega
    exact hmin _ hlt_sum ⟨S', σ', hsched', hK', rfl⟩
  have hsub : Finset.range (S j₀) ⊆
      (Finset.univ.erase j₀).biUnion fun j => Finset.Ico (S j) (S j + 3) := by
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨j, hne, h1, h2⟩ := hocc t ht
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
      Finset.mem_Ico.mpr ⟨h1, h2⟩⟩
  have hcard : S j₀ ≤ 3 * (w.length - 1) := by
    calc S j₀ = (Finset.range (S j₀)).card := (Finset.card_range _).symm
      _ ≤ ((Finset.univ.erase j₀).biUnion fun j => Finset.Ico (S j) (S j + 3)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase j₀, (Finset.Ico (S j) (S j + 3)).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ Finset.univ.erase j₀, 3 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.card_Ico]; omega
      _ = (Finset.univ.erase j₀).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = (w.length - 1) * 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      _ = 3 * (w.length - 1) := Nat.mul_comm _ _
  have hpos : 0 < w.length := Fin.pos j₀
  omega

/-- Partial sum of weighted completion times over jobs with index below `r`. -/
private def preSum (w : List ℕ) (S : Fin w.length → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin w.length => j.1 < r), w.get j * (S j + 3)

private theorem preSum_zero (w : List ℕ) (S : Fin w.length → ℕ) : preSum w S 0 = 0 := by
  simp [preSum]

private theorem preSum_succ (w : List ℕ) (S : Fin w.length → ℕ) (j : Fin w.length) :
    preSum w S (j.1 + 1) = preSum w S j.1 + w.get j * (S j + 3) := by
  unfold preSum
  have hset : Finset.univ.filter (fun i : Fin w.length => i.1 < j.1 + 1) =
      insert j (Finset.univ.filter (fun i : Fin w.length => i.1 < j.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), Nat.add_comm]

private theorem preSum_length (w : List ℕ) (S : Fin w.length → ℕ) :
    preSum w S w.length = ∑ j : Fin w.length, w.get j * (S j + 3) := by
  unfold preSum
  have hset : Finset.univ.filter (fun i : Fin w.length => i.1 < w.length) = Finset.univ := by
    ext i
    simp
  rw [hset]

/-- The certificate constructed from a feasible schedule `(S, σ)`. -/
private def certificateOf (w : List ℕ) (S : Fin w.length → ℕ)
    (σ : Fin 3 → Fin w.length → ℕ) : Certificate :=
  (List.finRange w.length).map fun j =>
    let pre := preSum w S j.1
    let c := S j + 3
    ((j.1, S j, c), (σ 0 j, σ 1 j, σ 2 j),
      (pre + c * w.get j, (List.range c).map fun t => pre + t * w.get j))

/-- Completeness: a well-formed instance with a feasible schedule passes `certificateOf`. -/
private theorem check_complete {w : List ℕ} {chains : List (ℕ × ℕ)} {K : ℕ}
    (hwf : WellFormed (w, chains, K)) {S : Fin w.length → ℕ} {σ : Fin 3 → Fin w.length → ℕ}
    (hS : IsNoWaitSchedule 3 w.length chains S σ)
    (hK : ∑ j, w.get j * (S j + 3) ≤ K) :
    check (w, chains, K) (certificateOf w S σ) = true := by
  obtain ⟨hnd, hbounds, hfst, hsnd, -⟩ := hwf
  dsimp only at hnd hbounds hfst hsnd
  set C := certificateOf w S σ
  have hClen : C.length = w.length := by simp [C, certificateOf]
  have hCget : ∀ (r : ℕ) (hr : r < w.length),
      C[r]'(by omega) =
        ((r, S ⟨r, hr⟩, S ⟨r, hr⟩ + 3), (σ 0 ⟨r, hr⟩, σ 1 ⟨r, hr⟩, σ 2 ⟨r, hr⟩),
          (preSum w S r + (S ⟨r, hr⟩ + 3) * w.get ⟨r, hr⟩,
            (List.range (S ⟨r, hr⟩ + 3)).map fun t => preSum w S r + t * w.get ⟨r, hr⟩)) := by
    intro r hr
    simp [C, certificateOf]
  have hfst_nd : (chains.map Prod.fst).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hfst a ha b hb h) hnd
  have hsnd_nd : (chains.map Prod.snd).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hsnd a ha b hb h) hnd
  -- Check each entry.
  have hent : (C.zip w).all (fun p => entryOk p.1 p.2) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
    rw [List.length_zip, hClen, Nat.min_self] at hr
    rw [List.getElem_zip, hCget r hr]
    set j : Fin w.length := ⟨r, hr⟩
    have hb0 := hS.2 0 j; have hb1 := hS.2 1 j; have hb2 := hS.2 2 j
    have h01 : σ 0 j ≠ σ 1 j := (hS.1.2.1 j).ne (by decide)
    have h02 : σ 0 j ≠ σ 2 j := (hS.1.2.1 j).ne (by decide)
    have h12 : σ 1 j ≠ σ 2 j := (hS.1.2.1 j).ne (by decide)
    simp only [entryOk, eStart, eComp, eM0, eM1, eM2, eTot, eSteps, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, List.length_map,
      List.length_range, List.length_append, List.length_tail, List.length_singleton]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, hb0.1⟩, hb0.2⟩, hb1.1⟩, hb1.2⟩, hb2.1⟩, hb2.2⟩, h01⟩, h02⟩, h12⟩,
      trivial⟩, ⟨by omega, ?_⟩⟩
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hq
    have ht' : t < S j + 3 := by
      simp only [List.length_zip, List.length_map, List.length_range, List.length_append,
        List.length_tail, List.length_singleton] at ht
      omega
    rw [List.getElem_zip, List.getElem_map, List.getElem_range]
    simp only [decide_eq_true_eq]
    have htail_len : ((List.range (S j + 3)).map fun k => preSum w S r + k * w.get j).tail.length =
        S j + 2 := by simp
    by_cases hlt : t < S j + 2
    · rw [List.getElem_append_left (by omega), List.getElem_tail, List.getElem_map,
        List.getElem_range]
      change preSum w S r + t * w[r] + w[r] = preSum w S r + (t + 1) * w[r]
      linarith
    · have hteq : t = S j + 2 := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      change preSum w S r + t * w[r] + w[r] = preSum w S r + (S j + 3) * w[r]
      rw [hteq]
      linarith
  -- Check the chain.
  have hchain : chainOk K C = true := by
    rw [chainOk, List.all_eq_true]
    intro pq hpq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpq
    have hk' : k < C.length + 1 := by simp at hk; omega
    rw [List.getElem_zip]
    cases k with
    | zero =>
      cases hn : w.length with
      | zero =>
        have hnil : C = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hnil, chainStep]
      | succ m =>
        have hl : (none :: C.map some)[0] = none := rfl
        have hr' : (C.map some ++ [none])[0]'(by simp) = some (C[0]'(by omega)) := by
          rw [List.getElem_append_left (by simp; omega)]
          simp
        rw [hl, hr', chainStep, hCget 0 (by omega)]
        have hrange : List.range (S ⟨0, by omega⟩ + 3) =
            0 :: List.map (· + 1) (List.range (S ⟨0, by omega⟩ + 2)) := by
          rw [show S ⟨0, by omega⟩ + 3 = (S ⟨0, by omega⟩ + 2) + 1 by omega, List.range_succ_eq_map]
        simp [headOk, eJob, eSteps, hrange, preSum_zero]
    | succ k =>
      have hl : (none :: C.map some)[k + 1]'(by simp; omega) = some (C[k]'(by omega)) := by simp
      rw [hl]
      by_cases hlt : k + 1 < w.length
      · have hr' : (C.map some ++ [none])[k + 1]'(by simp; omega) = some (C[k + 1]'(by omega)) := by
          rw [List.getElem_append_left (by simp; omega)]
          simp
        rw [hr', chainStep, hCget k (by omega), hCget (k + 1) hlt]
        have hrange : List.range (S ⟨k + 1, hlt⟩ + 3) =
            0 :: List.map (· + 1) (List.range (S ⟨k + 1, hlt⟩ + 2)) := by
          rw [show S ⟨k + 1, hlt⟩ + 3 = (S ⟨k + 1, hlt⟩ + 2) + 1 by omega, List.range_succ_eq_map]
        have hps := preSum_succ w S ⟨k, by omega⟩
        simp only [stepOk, eJob, eTot, eSteps, hrange, List.map_cons, List.headD_cons, zero_mul,
          Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, by rw [Nat.mul_comm, ← hps]⟩
      · have hkeq : k + 1 = w.length := by omega
        have hr' : (C.map some ++ [none])[k + 1]'(by simp; omega) = none := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [hClen, hkeq]
        rw [hr', chainStep, hCget k (by omega)]
        have hps := preSum_succ w S ⟨k, by omega⟩
        have hpl := preSum_length w S
        simp only [lastOk, eTot, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        rw [Nat.mul_comm, ← hps, hkeq, hpl]
        exact hK
  -- Check machine distinctness.
  have hdist : C.all (fun p => C.all (distinctMachines p)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨r₂, hr₂, rfl⟩ := List.getElem_of_mem hq
    rw [hCget r₁ (by omega), hCget r₂ (by omega)]
    simp only [distinctMachines, eJob, eM0, eM1, eM2, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases heq : r₁ = r₂
    · exact Or.inl heq
    · have hne : (⟨r₁, by omega⟩ : Fin w.length) ≠ ⟨r₂, by omega⟩ :=
        fun h => heq (congrArg Fin.val h)
      exact Or.inr ⟨⟨(hS.1.1 0).ne hne, (hS.1.1 1).ne hne⟩, (hS.1.1 2).ne hne⟩
  -- Check precedence.
  have hprec : chains.all (fun a =>
      !decide (eStart (C.getD a.2 defaultEntry) < eComp (C.getD a.1 defaultEntry))) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨h1, h2⟩ := hbounds a ha
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      hCget a.1 h1, hCget a.2 h2]
    simp only [eStart, eComp, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact noWait_prec_le hS (a := ⟨a.1, h1⟩) (b := ⟨a.2, h2⟩) ha
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hfst_nd, hsnd_nd⟩, ?_⟩, ⟨hClen, hent⟩⟩, hchain⟩, hdist⟩, hprec⟩
  rw [List.all_eq_true]
  intro a ha
  simpa [Bool.and_eq_true, decide_eq_true_eq] using hbounds a ha

/-! ### Canonical endpoint projection scans for `chains` -/

/-- The closing bit that turns a raw binary natural into its canonical code. -/
private def closeBit (l : Option Bool) : List Bool := if l = some false then [true] else []

/-- Finite-state scan projecting a framed pair `delimit q ++ r` to the canonical code of `q`
(`takeFst = true`) or `r` (`takeFst = false`). Adapted from the canonicalization scan of
`CSLibExt.Complexity.NPComplete.BanksWinnerMemNP`. -/
private def projStep (takeFst : Bool) :
    Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (false, false, l), true => ((false, true, l), [])
  | (false, true, _), b => ((false, false, some b), if takeFst then [b] else [])
  | (false, false, l), false => ((true, false, none), if takeFst then closeBit l else [])
  | (true, _, _), b => ((true, false, some b), if takeFst then [] else [b])

private def projFinish (takeFst : Bool) : Bool × Bool × Option Bool → List Bool
  | (true, _, l) => if takeFst then [] else closeBit l
  | (false, _, _) => []

private theorem scan_proj_rest (takeFst : Bool) (r : List Bool) (p : Bool) (l : Option Bool) :
    scan (projStep takeFst) (projFinish takeFst) (true, p, l) r =
      if takeFst then [] else r ++ closeBit (r.getLast?.or l) := by
  induction r generalizing p l with
  | nil => cases takeFst <;> simp [scan, projFinish]
  | cons b r ih =>
    cases takeFst <;>
      simp [scan, projStep, ih, List.getLast?_cons, Option.some_or, Option.or_some]

private theorem scan_proj_frame (takeFst : Bool) (q r : List Bool) (l : Option Bool) :
    scan (projStep takeFst) (projFinish takeFst) (false, false, l) (delimit q ++ r) =
      if takeFst then q ++ closeBit (q.getLast?.or l)
      else r ++ closeBit r.getLast? := by
  induction q generalizing l with
  | nil =>
    cases takeFst <;> simp [delimit, scan, projStep, scan_proj_rest]
  | cons b q ih =>
    cases takeFst <;>
      simp [delimit, scan, projStep, ih, List.getLast?_cons, Option.some_or, Option.or_some]

private theorem append_closeBit (p : List Bool) :
    p ++ closeBit p.getLast? = bitEncode (decodeNat p) := by
  rw [BinaryNatEncoding.bitEncode_nat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, closeBit,
    Cslib.Complexity.FramedCNF.normalizeNat]
  split_ifs <;> simp

private theorem scan_proj_pair (takeFst : Bool) {p : List Bool} {e : ℕ × ℕ}
    (h : bitDecode p = some e) :
    scan (projStep takeFst) (projFinish takeFst) (false, false, none) p =
      bitEncode (if takeFst then e.1 else e.2) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨q, r, rfl, hq, hr⟩ := decoded_pair_parts h
  have h₁ : decodeNat q = e₁ := Option.some.inj hq
  have h₂ : decodeNat r = e₂ := Option.some.inj hr
  rw [scan_proj_frame, Option.or_none]
  cases takeFst
  · simp [append_closeBit, h₂]
  · simp [append_closeBit, h₁]

/-- Projected endpoint codes of a raw list of arcs, framed. -/
private def projCodes (takeFst : Bool) : List Bool → List Bool :=
  frameMap (projStep takeFst) (projFinish takeFst) (false, false, none)

private theorem countCheck_proj (takeFst : Bool) {r : List Bool} {chains : List (ℕ × ℕ)}
    (h : bitDecode r = some chains) :
    FrameCount.countCheck false (projCodes takeFst r) [true, true] =
      decide (chains.map fun a => if takeFst then a.1 else a.2).Nodup := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some chains at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [projCodes, blocks_decode_sound hps, frameMap_frames]
  have hmap : (ps.map fun p => delimit (scan (projStep takeFst) (projFinish takeFst)
      (false, false, none) p)) =
      ((chains.map fun a => if takeFst then a.1 else a.2).map bitEncode).map delimit := by
    clear h hps hm
    induction hf with
    | nil => rfl
    | cons ha _ ih => simp [scan_proj_pair takeFst ha, ih]
  have hinj : Function.Injective (bitEncode (α := ℕ)) := fun a b hab => by
    have h := congrArg (bitDecode (α := ℕ)) hab
    rw [bitDecode_bitEncode, bitDecode_bitEncode] at h
    exact Option.some.inj h
  rw [hmap]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro hall s
    by_cases hs : s ∈ (chains.map fun a => if takeFst then a.1 else a.2).map bitEncode
    · have := hall s hs
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  · intro hc s _
    have := hc s
    omega

/-! ### Testing `a + b = c` with the SUBSET-SUM verifier -/

/-- The SUBSET-SUM instance with numbers `a` and `b` and target `c`, adapted from
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`. -/
private def sumInstance (a b c : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat b))

private theorem ssCheck_sumInstance (a b c : List Bool) :
    Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance a b c) [true, true] =
      decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : sumInstance a b c =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [sumInstance, Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => sumInstance (a s) (b s) (c s) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  have h := (polyPair hs (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hfun : (fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s))) =
      fun s => Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance (a s) (b s) (c s))
        [true, true] := funext fun s => (ssCheck_sumInstance _ _ _).symm
  rw [hfun]
  exact h

/-! ### The check on raw bit strings -/

private def weightsRaw (x : List Bool) : List Bool := firstFrame x
private def chainsRaw (x : List Bool) : List Bool := firstFrame (afterFrame x)
private def boundRaw (x : List Bool) : List Bool := afterFrame (afterFrame x)

private def jobRaw (e : List Bool) : List Bool := firstFrame (firstFrame e)
private def startRaw (e : List Bool) : List Bool := firstFrame (afterFrame (firstFrame e))
private def compRaw (e : List Bool) : List Bool := afterFrame (afterFrame (firstFrame e))
private def m0Raw (e : List Bool) : List Bool := firstFrame (firstFrame (afterFrame e))
private def m1Raw (e : List Bool) : List Bool := firstFrame (afterFrame (firstFrame (afterFrame e)))
private def m2Raw (e : List Bool) : List Bool := afterFrame (afterFrame (firstFrame (afterFrame e)))
private def totRaw (e : List Bool) : List Bool := firstFrame (afterFrame (afterFrame e))
private def stepsRaw (e : List Bool) : List Bool := afterFrame (afterFrame (afterFrame e))

private def arcInBoundsRaw (wRaw a : List Bool) : Bool :=
  frameLt (firstFrame a) wRaw && frameLt (afterFrame a) wRaw

private def addStepRaw (wj a b : List Bool) : Bool :=
  decide (decodeNat a + decodeNat wj = decodeNat b)

private def entryRaw (_c e wj : List Bool) : Bool :=
  decide (decodeNat (startRaw e) + decodeNat [true, true] = decodeNat (compRaw e)) &&
    !decide (decodeNat (m0Raw e) < decodeNat (startRaw e)) &&
    decide (decodeNat (m0Raw e) < decodeNat (compRaw e)) &&
    !decide (decodeNat (m1Raw e) < decodeNat (startRaw e)) &&
    decide (decodeNat (m1Raw e) < decodeNat (compRaw e)) &&
    !decide (decodeNat (m2Raw e) < decodeNat (startRaw e)) &&
    decide (decodeNat (m2Raw e) < decodeNat (compRaw e)) &&
    !decide (decodeNat (m0Raw e) = decodeNat (m1Raw e)) &&
    !decide (decodeNat (m0Raw e) = decodeNat (m2Raw e)) &&
    !decide (decodeNat (m1Raw e) = decodeNat (m2Raw e)) &&
    frameCountEq (compRaw e) (stepsRaw e) &&
    all2 addStepRaw wj (stepsRaw e) (afterFrame (stepsRaw e) ++ delimit (totRaw e))

private def chainStepRaw (KRaw p q : List Bool) : Bool :=
  if p.isEmpty then
    if q.isEmpty then true
    else (jobRaw q).isEmpty && (firstFrame (stepsRaw q)).isEmpty
  else
    if q.isEmpty then !decide (decodeNat KRaw < decodeNat (totRaw p))
    else decide (decodeNat (jobRaw p) + decodeNat [true] = decodeNat (jobRaw q)) &&
      decide (decodeNat (totRaw p) = decodeNat (firstFrame (stepsRaw q)))

private def distinctRaw (p q : List Bool) : Bool :=
  decide (decodeNat (jobRaw p) = decodeNat (jobRaw q)) ||
    (!decide (decodeNat (m0Raw p) = decodeNat (m0Raw q)) &&
      !decide (decodeNat (m1Raw p) = decodeNat (m1Raw q)) &&
      !decide (decodeNat (m2Raw p) = decodeNat (m2Raw q)))

private def precRaw (Cw a : List Bool) : Bool :=
  !decide (decodeNat (startRaw (frameAt (afterFrame a) Cw)) <
    decodeNat (compRaw (frameAt (firstFrame a) Cw)))

private def checkRaw (x w : List Bool) : Bool :=
  FrameCount.countCheck false (projCodes true (chainsRaw x)) [true, true] &&
    FrameCount.countCheck false (projCodes false (chainsRaw x)) [true, true] &&
    allF arcInBoundsRaw (weightsRaw x) (chainsRaw x) &&
    all2 entryRaw [] w (weightsRaw x) &&
    all2 chainStepRaw (boundRaw x) (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun W p => allF distinctRaw p W) w w &&
    allF precRaw w (chainsRaw x)

/-- The verifier on raw bit strings. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := F3UnitChainsWeightedCompletionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### Relating the raw check to the decoded check -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp [this]

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem ne_nil_of_decode_entry {p : List Bool} {e : Entry}
    (h : bitDecode (α := Entry) p = some e) : p ≠ [] := by
  rintro rfl
  have h0 : bitDecode (α := Entry) [] = none := rfl
  rw [h0] at h
  cases h

private theorem decode_entry_fields {p : List Bool} {e : Entry} (h : bitDecode p = some e) :
    decodeNat (jobRaw p) = eJob e ∧
      decodeNat (startRaw p) = eStart e ∧
      decodeNat (compRaw p) = eComp e ∧
      decodeNat (m0Raw p) = eM0 e ∧
      decodeNat (m1Raw p) = eM1 e ∧
      decodeNat (m2Raw p) = eM2 e ∧
      decodeNat (totRaw p) = eTot e ∧
      bitDecode (α := List ℕ) (stepsRaw p) = some (eSteps e) := by
  obtain ⟨⟨j, s, c⟩, ⟨t₀, t₁, t₂⟩, ⟨tot, M⟩⟩ := e
  obtain ⟨h0, hp1⟩ := decode_pair_fields h
  obtain ⟨hj, hsc⟩ := decode_pair_fields h0
  obtain ⟨hs, hc⟩ := decode_pair_fields hsc
  obtain ⟨h1, h2⟩ := decode_pair_fields hp1
  obtain ⟨ht0, ht12⟩ := decode_pair_fields h1
  obtain ⟨ht1, ht2⟩ := decode_pair_fields ht12
  obtain ⟨htot, hM⟩ := decode_pair_fields h2
  exact ⟨decodeNat_eq_of_decode hj, decodeNat_eq_of_decode hs, decodeNat_eq_of_decode hc,
    decodeNat_eq_of_decode ht0, decodeNat_eq_of_decode ht1, decodeNat_eq_of_decode ht2,
    decodeNat_eq_of_decode htot, hM⟩

private theorem firstFrame_steps_decode {s : List Bool} {M : List ℕ}
    (h : bitDecode (α := List ℕ) s = some M) :
    decodeNat (firstFrame s) = M.headD 0 := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
  cases hf with
  | nil => rfl
  | cons hb _ =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, List.headD_cons]
    exact decodeNat_eq_of_decode hb

private theorem afterFrame_steps_append_decode {s t : List Bool} {M : List ℕ} {tot : ℕ}
    (hM : bitDecode (α := List ℕ) s = some M) (ht : bitDecode (α := ℕ) t = some tot) :
    bitDecode (α := List ℕ) (afterFrame s ++ delimit t) = some (M.tail ++ [tot]) := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode hM
  have hdec : ∀ (cs : List (List Bool)) (ns : List ℕ),
      List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) cs ns →
      bitDecode (α := List ℕ) ((cs.map delimit).flatten) = some ns := by
    intro cs ns hcs
    change (undelimitBlocks ((cs.map delimit).flatten)).bind (List.mapM bitDecode) = some ns
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr hcs
  cases hf with
  | nil =>
    have h1 : afterFrame (([].map delimit).flatten) ++ delimit t = ([t].map delimit).flatten := by
      simp
    rw [h1]
    exact hdec [t] [tot] (List.Forall₂.cons ht List.Forall₂.nil)
  | @cons b₀ m₀ bs' ms' _ hrest =>
    have h1 : afterFrame (((b₀ :: bs').map delimit).flatten) ++ delimit t =
        ((bs' ++ [t]).map delimit).flatten := by
      simp [afterFrame_delimit]
    rw [h1]
    exact hdec (bs' ++ [t]) (ms' ++ [tot])
      (List.rel_append hrest (List.Forall₂.cons ht List.Forall₂.nil))

private theorem entryRaw_eq {p q : List Bool} {e : Entry} {wj : ℕ}
    (hp : bitDecode p = some e) (hq : bitDecode q = some wj) :
    entryRaw [] p q = entryOk e wj := by
  obtain ⟨-, hs, hc, ht0, ht1, ht2, htot, hM⟩ := decode_entry_fields hp
  have htot' : bitDecode (α := ℕ) (totRaw p) = some (eTot e) := by
    change some (decodeNat (totRaw p)) = some (eTot e)
    rw [htot]
  have htail := afterFrame_steps_append_decode hM htot'
  have h3 : decodeNat [true, true] = 3 := rfl
  have hfc := frameCountEq_decode hM (compRaw p)
  have ha2 : all2 addStepRaw q (stepsRaw p) (afterFrame (stepsRaw p) ++ delimit (totRaw p)) =
      (decide ((eSteps e).length = ((eSteps e).tail ++ [eTot e]).length) &&
        ((eSteps e).zip ((eSteps e).tail ++ [eTot e])).all fun r => decide (r.1 + wj = r.2)) := by
    refine all2_decode (Q := fun a b => decide (a + wj = b)) hM htail fun x y a b hx hy => ?_
    simp [addStepRaw, decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hy,
      decodeNat_eq_of_decode hq]
  simp only [entryRaw, entryOk, hs, hc, ht0, ht1, ht2, h3, hfc, ha2]

private theorem chainRaw_eq {KRaw w : List Bool} {K : ℕ} {C : Certificate}
    (hK : bitDecode KRaw = some K) (hw : bitDecode w = some C) :
    all2 chainStepRaw KRaw (delimit [] ++ w) (w ++ delimit []) = chainOk K C := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode hw
  have hL : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have hR : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by simp
  rw [hL, hR, all2_frames]
  have hlen : ([] :: bs).length = (bs ++ [[]]).length := by simp
  rw [decide_eq_true hlen, Bool.true_and, chainOk]
  let R : List Bool → Option Entry → Prop := fun b o =>
    match o with | none => b = [] | some e => bitDecode b = some e
  have hstep_opt : ∀ {p q : List Bool} {op oq : Option Entry},
      R p op → R q oq → chainStepRaw KRaw p q = chainStep K op oq := by
    intro p q op oq hp oqh
    have h1 : decodeNat [true] = 1 := rfl
    cases op with
    | none =>
      subst hp
      cases oq with
      | none => subst oqh; rfl
      | some e =>
        have hne : q.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_entry oqh)
        obtain ⟨hj, -, -, -, -, -, -, hM⟩ := decode_entry_fields oqh
        simp [chainStepRaw, hne, isEmpty_eq, hj, firstFrame_steps_decode hM, chainStep, headOk]
    | some e₁ =>
      have hne₁ : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_entry hp)
      obtain ⟨hj₁, -, -, -, -, -, htot₁, -⟩ := decode_entry_fields hp
      cases oq with
      | none =>
        subst oqh
        simp [chainStepRaw, hne₁, htot₁, decodeNat_eq_of_decode hK, chainStep, lastOk]
      | some e₂ =>
        have hne₂ : q.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_entry oqh)
        obtain ⟨hj₂, -, -, -, -, -, -, hM₂⟩ := decode_entry_fields oqh
        simp [chainStepRaw, hne₁, hne₂, hj₁, hj₂, htot₁, h1, firstFrame_steps_decode hM₂,
          chainStep, stepOk]
  have hrel : List.Forall₂ R bs (C.map some) := by
    clear hL hR hlen hw
    induction hf with
    | nil => exact List.Forall₂.nil
    | cons h _ ih => exact List.Forall₂.cons h ih
  have hrelL : List.Forall₂ R ([] :: bs) (none :: C.map some) := List.Forall₂.cons rfl hrel
  have hrelR : List.Forall₂ R (bs ++ [[]]) (C.map some ++ [none]) :=
    List.rel_append hrel (List.Forall₂.cons rfl List.Forall₂.nil)
  have hzip : ∀ {xs ys : List (List Bool)} {os ps : List (Option Entry)},
      List.Forall₂ R xs os → List.Forall₂ R ys ps →
      ((xs.zip ys).all fun p => chainStepRaw KRaw p.1 p.2) =
        ((os.zip ps).all fun pq => chainStep K pq.1 pq.2) := by
    intro xs ys os ps h1 h2
    induction h1 generalizing ys ps with
    | nil => cases h2 <;> rfl
    | cons ha _ ih =>
      cases h2 with
      | nil => rfl
      | cons hb hrest =>
        simp only [List.zip_cons_cons, List.all_cons, hstep_opt ha hb, ih hrest]
  exact hzip hrelL hrelR

private theorem distinctRaw_eq {p q : List Bool} {e₁ e₂ : Entry}
    (hp : bitDecode p = some e₁) (hq : bitDecode q = some e₂) :
    distinctRaw p q = distinctMachines e₁ e₂ := by
  obtain ⟨hj₁, -, -, h0₁, h1₁, h2₁, -, -⟩ := decode_entry_fields hp
  obtain ⟨hj₂, -, -, h0₂, h1₂, h2₂, -, -⟩ := decode_entry_fields hq
  simp [distinctRaw, distinctMachines, hj₁, hj₂, h0₁, h0₂, h1₁, h1₂, h2₁, h2₂]

private theorem checkRaw_eq {x w : List Bool} {i : F3UnitChainsWeightedCompletionInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨ws, chains, K⟩ := i
  obtain ⟨hws, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hch, hK⟩ := decode_pair_fields hx₁
  have h1 : FrameCount.countCheck false (projCodes true (chainsRaw x)) [true, true] =
      decide (chains.map Prod.fst).Nodup := by
    simpa [chainsRaw] using countCheck_proj true hch
  have h2 : FrameCount.countCheck false (projCodes false (chainsRaw x)) [true, true] =
      decide (chains.map Prod.snd).Nodup := by
    simpa [chainsRaw] using countCheck_proj false hch
  have h3 : allF arcInBoundsRaw (weightsRaw x) (chainsRaw x) =
      chains.all fun a => decide (a.1 < ws.length) && decide (a.2 < ws.length) := by
    refine allF_decode hch fun p a hp => ?_
    obtain ⟨ha₁, ha₂⟩ := decode_pair_fields hp
    simp [arcInBoundsRaw, weightsRaw, frameLt_decode hws, decodeNat_eq_of_decode ha₁,
      decodeNat_eq_of_decode ha₂]
  have h4 : all2 entryRaw [] w (weightsRaw x) =
      (decide (C.length = ws.length) && (C.zip ws).all fun p => entryOk p.1 p.2) :=
    all2_decode hw hws fun _ _ _ _ hp hq => entryRaw_eq hp hq
  have h5 : all2 chainStepRaw (boundRaw x) (delimit [] ++ w) (w ++ delimit []) = chainOk K C :=
    chainRaw_eq hK hw
  have h6 : allF (fun W p => allF distinctRaw p W) w w =
      C.all (fun p => C.all (distinctMachines p)) := by
    refine allF_decode hw fun p e₁ hp => ?_
    exact allF_decode hw fun q e₂ hq => distinctRaw_eq hp hq
  simp only [checkRaw, check, h1, h2, h3, h4, h5, h6]
  by_cases hvalid : C.length = ws.length ∧ ∀ a ∈ chains, a.1 < ws.length ∧ a.2 < ws.length
  · obtain ⟨hlen, hb⟩ := hvalid
    congr 1
    have hch' : (undelimitBlocks (chainsRaw x)).bind (List.mapM bitDecode) = some chains := hch
    obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hch'
    have hfa := List.mapM_eq_some_iff_forall₂.mp hm
    simp only [allF, hps]
    have hloop : ∀ {bs : List (List Bool)} {cs : List (ℕ × ℕ)},
        List.Forall₂ (fun b a => bitDecode (α := ℕ × ℕ) b = some a) bs cs →
        (∀ a ∈ cs, a.1 < ws.length ∧ a.2 < ws.length) →
        bs.all (precRaw w) = cs.all fun a =>
          !decide (eStart (C.getD a.2 defaultEntry) < eComp (C.getD a.1 defaultEntry)) := by
      intro bs cs hrel hcs
      induction hrel with
      | nil => rfl
      | @cons p a _ _ hp _ ih =>
        obtain ⟨ha₁, ha₂⟩ := decode_pair_fields hp
        have h1' : decodeNat (firstFrame p) = a.1 := decodeNat_eq_of_decode ha₁
        have h2' : decodeNat (afterFrame p) = a.2 := decodeNat_eq_of_decode ha₂
        obtain ⟨hlt₁, hlt₂⟩ := hcs a (List.mem_cons_self ..)
        have hf₁ := frameAt_decode hw (j := firstFrame p) (by omega)
        have hf₂ := frameAt_decode hw (j := afterFrame p) (by omega)
        obtain ⟨-, -, hc₁, -, -, -, -, -⟩ := decode_entry_fields hf₁
        obtain ⟨-, hs₂, -, -, -, -, -, -⟩ := decode_entry_fields hf₂
        simp only [List.all_cons, ih fun a ha => hcs a (List.mem_cons_of_mem _ ha)]
        congr 1
        simp only [precRaw, hc₁, hs₂, h1', h2']
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact hloop hfa hb
  · push Not at hvalid
    by_cases hlen : C.length = ws.length
    · obtain ⟨a, ha, hbad⟩ := hvalid hlen
      have hfalse : (chains.all fun a => decide (a.1 < ws.length) && decide (a.2 < ws.length)) =
          false := by
        rw [List.all_eq_false]
        exact ⟨a, ha, by simp; omega⟩
      simp [hfalse]
    · simp [hlen]

private theorem verify_of_decode {x w : List Bool} {i : F3UnitChainsWeightedCompletionInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := F3UnitChainsWeightedCompletionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyJobRaw : IsPolyTime jobRaw := polyFirstFrame.comp polyFirstFrame
private theorem polyStartRaw : IsPolyTime startRaw :=
  (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
private theorem polyCompRaw : IsPolyTime compRaw :=
  (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
private theorem polyM0Raw : IsPolyTime m0Raw :=
  (polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame
private theorem polyM1Raw : IsPolyTime m1Raw :=
  ((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem polyM2Raw : IsPolyTime m2Raw :=
  ((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame
private theorem polyTotRaw : IsPolyTime totRaw :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
private theorem polyStepsRaw : IsPolyTime stepsRaw :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hnil := polyConst []
  have hws := hX.comp hF
  have hch := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  -- Chain endpoint multiplicity checks.
  have hcount (b : Bool) : IsPolyTime fun s =>
      FrameCount.countCheck false (projCodes b (chainsRaw (X s))) [true, true] :=
    (polyPair (hch.comp (polyFrameMap (projStep b) (projFinish b) (false, false, none)))
      (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have h1 := hcount true
  have h2 := hcount false
  -- Chain endpoints in bounds.
  have hArcBd : IsPolyTime fun s => arcInBoundsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (hA.comp hF) hF) (polyFrameLt (hA.comp hA) hF)
  have h3 := polyAllF hArcBd hws hch
  -- Per-entry check.
  have hAddStep : IsPolyTime fun s =>
      addStepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAddEq (hA.comp hF) hF (hA.comp hA)
  have he := hA.comp hF
  have hwj := hA.comp hA
  have hEntry : IsPolyTime fun s =>
      entryRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and
        (polyAddEq (he.comp polyStartRaw) (polyConst [true, true]) (he.comp polyCompRaw))
        (polyNotB (polyNatLt (he.comp polyM0Raw) (he.comp polyStartRaw))))
        (polyNatLt (he.comp polyM0Raw) (he.comp polyCompRaw)))
        (polyNotB (polyNatLt (he.comp polyM1Raw) (he.comp polyStartRaw))))
        (polyNatLt (he.comp polyM1Raw) (he.comp polyCompRaw)))
        (polyNotB (polyNatLt (he.comp polyM2Raw) (he.comp polyStartRaw))))
        (polyNatLt (he.comp polyM2Raw) (he.comp polyCompRaw)))
        (polyNotB (polyNatEq (he.comp polyM0Raw) (he.comp polyM1Raw))))
        (polyNotB (polyNatEq (he.comp polyM0Raw) (he.comp polyM2Raw))))
        (polyNotB (polyNatEq (he.comp polyM1Raw) (he.comp polyM2Raw))))
        (polyFrameCountEq (he.comp polyCompRaw) (he.comp polyStepsRaw)))
        (polyAll2 hAddStep hwj (he.comp polyStepsRaw)
          (polyAppend ((he.comp polyStepsRaw).comp hA) ((he.comp polyTotRaw).comp polyDelimit)))
  have h4 := polyAll2 hEntry hnil hW hws
  -- Running-total and job-index chain check.
  have htrue : IsPolyTime fun _ : List Bool => true := hnil.comp hE
  have hp := hA.comp hF
  have hq := hA.comp hA
  have hChainStep : IsPolyTime fun s =>
      chainStepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (hp.comp hE)
      (polyIteB (hq.comp hE) htrue
        (combine Bool.and ((hq.comp polyJobRaw).comp hE)
          (((hq.comp polyStepsRaw).comp hF).comp hE)))
      (polyIteB (hq.comp hE)
        (polyNotB (polyNatLt hF (hp.comp polyTotRaw)))
        (combine Bool.and
          (polyAddEq (hp.comp polyJobRaw) (polyConst [true]) (hq.comp polyJobRaw))
          (polyNatEq (hp.comp polyTotRaw) ((hq.comp polyStepsRaw).comp hF))))
  have h5 := polyAll2 hChainStep hK (polyPack hnil hW) (polyAppend hW (polyConst (delimit [])))
  -- Machine distinctness check.
  have hDist : IsPolyTime fun s => distinctRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp polyJobRaw) (hA.comp polyJobRaw))
      (combine Bool.and
        (combine Bool.and
          (polyNotB (polyNatEq (hF.comp polyM0Raw) (hA.comp polyM0Raw)))
          (polyNotB (polyNatEq (hF.comp polyM1Raw) (hA.comp polyM1Raw))))
        (polyNotB (polyNatEq (hF.comp polyM2Raw) (hA.comp polyM2Raw))))
  have hDistRow : IsPolyTime fun s => allF distinctRaw (afterFrame s) (firstFrame s) :=
    polyAllF hDist hA hF
  have h6 := polyAllF (P := fun W p => allF distinctRaw p W) hDistRow hW hW
  -- Precedence check.
  have hPrec : IsPolyTime fun s => precRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatLt
      ((polyFrameAt (hA.comp hA) hF).comp polyStartRaw)
      ((polyFrameAt (hA.comp hF) hF).comp polyCompRaw))
  have h7 := polyAllF hPrec hW hch
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h1 h2) h3) h4) h5) h6) h7

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable F3UnitChainsWeightedCompletionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have hnat3 : PolyDecodable (ℕ × ℕ × ℕ) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod hnat3 (polyDecodable_prod hnat3
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Certificate size bound -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_bitEncode_nat3 (a b c : ℕ) :
    (bitEncode (a, b, c)).length = 2 * a.size + 2 * b.size + c.size + 2 := by
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode c)).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_bitEncode_entry (e : Entry) :
    (bitEncode e).length =
      2 * (2 * (eJob e).size + 2 * (eStart e).size + (eComp e).size + 2) + 1 +
      (2 * (2 * (eM0 e).size + 2 * (eM1 e).size + (eM2 e).size + 2) + 1 +
        (2 * (eTot e).size + 1 + (bitEncode (eSteps e)).length)) := by
  obtain ⟨⟨j, s, c⟩, ⟨t₀, t₁, t₂⟩, ⟨tot, M⟩⟩ := e
  change (delimit (bitEncode (j, s, c)) ++
    (delimit (bitEncode (t₀, t₁, t₂)) ++ (delimit (bitEncode tot) ++ bitEncode M))).length = _
  simp only [List.length_append, length_delimit, length_bitEncode_nat3,
    BinaryNatEncoding.length_bitEncode]

private theorem length_encode_cert_le (C : Certificate) (y : ℕ)
    (h : ∀ e ∈ C, (eJob e).size ≤ 3 * y ∧ (eStart e).size ≤ 3 * y ∧ (eComp e).size ≤ 3 * y ∧
      (eM0 e).size ≤ 3 * y ∧ (eM1 e).size ≤ 3 * y ∧ (eM2 e).size ≤ 3 * y ∧
      (eTot e).size ≤ y ∧ (eSteps e).length ≤ 3 * y ∧ ∀ u ∈ eSteps e, u.size ≤ y) :
    (bitEncode C).length ≤ C.length * (12 * y ^ 2 + 130 * y + 23) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e C ih =>
    obtain ⟨hj, hs, hc, h0, h1, h2, htot, hml, hms⟩ := h e (by simp)
    have hC := ih fun e' he' => h e' (by simp [he'])
    have hM := list_nat_encode_length_le (eSteps e) y hms
    have hM' : (bitEncode (eSteps e)).length ≤ 3 * y * (2 * y + 1) :=
      hM.trans (Nat.mul_le_mul_right _ hml)
    have heLen := length_bitEncode_entry e
    change (delimit (bitEncode e) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    nlinarith

/-- On an encoding `x` of a well-formed feasible instance, the certificate built from a compressed
schedule has at most `200 * (|x| + 1) ^ 3` bits. -/
private theorem length_certificate_le {x : List Bool} {w : List ℕ} {chains : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode (α := F3UnitChainsWeightedCompletionInstance) x = some (w, chains, K))
    {S : Fin w.length → ℕ} {σ : Fin 3 → Fin w.length → ℕ}
    (hS : IsNoWaitSchedule 3 w.length chains S σ)
    (hK : ∑ j, w.get j * (S j + 3) ≤ K)
    (hb : ∀ j, S j + 3 ≤ 3 * w.length) :
    (bitEncode (certificateOf w S σ)).length ≤ 200 * (x.length + 1) ^ 3 := by
  obtain ⟨ww, x₁, rfl, hww, hx₁⟩ := decoded_pair_parts hx
  obtain ⟨chw, Kw, rfl, _, hKw⟩ := decoded_pair_parts hx₁
  set y := (delimit ww ++ (delimit chw ++ Kw)).length + 1 with hy_def
  have hy : y = 2 * ww.length + 2 * chw.length + Kw.length + 3 := by
    simp only [hy_def, List.length_append, length_delimit]
    omega
  have hn : w.length ≤ ww.length := decoded_list_length_le hww
  have hKS : K.size ≤ y := by
    have := size_decodeNat_le Kw
    rw [decodeNat_eq_of_decode hKw] at this
    omega
  have hsmall : ∀ m, m ≤ 3 * w.length → m.size ≤ 3 * y := fun m hm => by
    have h1 : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  have hentry : ∀ e ∈ certificateOf w S σ,
      (eJob e).size ≤ 3 * y ∧ (eStart e).size ≤ 3 * y ∧ (eComp e).size ≤ 3 * y ∧
      (eM0 e).size ≤ 3 * y ∧ (eM1 e).size ≤ 3 * y ∧ (eM2 e).size ≤ 3 * y ∧
      (eTot e).size ≤ y ∧ (eSteps e).length ≤ 3 * y ∧ ∀ u ∈ eSteps e, u.size ≤ y := by
    intro e he
    simp only [certificateOf, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨j, rfl⟩ := he
    have hcj : S j + 3 ≤ 3 * w.length := hb j
    have hm0 := (hS.2 0 j).2; have hm1 := (hS.2 1 j).2; have hm2 := (hS.2 2 j).2
    have htot_le : preSum w S j.1 + (S j + 3) * w.get j ≤ K := by
      have hps := preSum_succ w S j
      have hsub : preSum w S (j.1 + 1) ≤ preSum w S w.length := by
        unfold preSum
        exact Finset.sum_le_sum_of_subset fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact i.isLt
      rw [preSum_length] at hsub
      rw [Nat.mul_comm, ← hps]
      exact hsub.trans hK
    dsimp only [eJob, eStart, eComp, eM0, eM1, eM2, eTot, eSteps]
    refine ⟨hsmall _ (by omega), hsmall _ (by omega), hsmall _ hcj,
      hsmall _ (by omega), hsmall _ (by omega), hsmall _ (by omega),
      (Nat.size_le_size htot_le).trans hKS, by simp; omega, fun u hu => ?_⟩
    simp only [List.mem_map, List.mem_range] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have hu_le : preSum w S j.1 + t * w.get j ≤ K :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht.le) _).trans htot_le
    exact (Nat.size_le_size hu_le).trans hKS
  have hl := length_encode_cert_le (certificateOf w S σ) y hentry
  have hlen : (certificateOf w S σ).length ≤ y := by simp [certificateOf]; omega
  have hy1 : 1 ≤ y := by omega
  calc (bitEncode (certificateOf w S σ)).length
      ≤ (certificateOf w S σ).length * (12 * y ^ 2 + 130 * y + 23) := hl
    _ ≤ y * (12 * y ^ 2 + 130 * y + 23) := Nat.mul_le_mul_right _ hlen
    _ ≤ 200 * y ^ 3 := by nlinarith

/-- **NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsNoWaitWeightedCompletion_mem_NP :
    o3UnitChainsNoWaitWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsWeightedCompletionInstance) x with
  | none =>
    simp [o3UnitChainsNoWaitWeightedCompletionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨w, chains, K⟩ := i
    simp only [o3UnitChainsNoWaitWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨S, σ, hS, hK, hb⟩ := exists_bounded_schedule hf
      have hc := check_complete hwf hS hK
      refine ⟨bitEncode (certificateOf w S σ), ?_, ?_⟩
      · simpa using length_certificate_le hx hS hK hb
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w', -, hv⟩
      cases hw' : bitDecode (α := Certificate) w' with
      | none => simp [verify_of_decode_none_right hw'] at hv
      | some C =>
        rw [verify_of_decode hx hw'] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletion
