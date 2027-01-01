/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
* `checkPoly`: polynomial-time operations on decoded lists suffice for the endpoint,
  entry and precedence checks. For the chain check a Boolean tag distinguishes the
  two padding positions from job entries.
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
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open DecodedInputTests (mem_NP_of_checks)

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

/-! ### Polynomial time on decoded inputs -/

private theorem entryPoly : PolyRaw fun z : Entry × ℕ => entryOk z.1 z.2 := by
  simp only [entryOk, eStart, eComp, eM0, eM1, eM2, eSteps, eTot, ← List.drop_one]
  apply PolyRaw.and_comp (by fun_prop)
  apply PolyRaw.and_comp (by fun_prop)
  apply PolyRaw.all_comp
  · have h : PolyRaw fun z : Entry × ℕ =>
        (z.1.2.2.2, z.1.2.2.2.drop 1 ++ [z.1.2.2.1]) := by fun_prop
    exact h.comp PolyRaw.zip
  · fun_prop

-- Tag the padding rather than reserving a special job index or running total.
private theorem chainPoly : PolyRaw fun z : ℕ × Certificate => chainOk z.1 z.2 := by
  let tag : Option Entry → Bool × Entry
    | none => (false, defaultEntry)
    | some e => (true, e)
  let step (K : ℕ) (p q : Bool × Entry) :=
    if p.1 then (if q.1 then stepOk p.2 q.2 else lastOk K p.2)
    else if q.1 then headOk q.2 else true
  have hs (K : ℕ) (p q : Option Entry) : step K (tag p) (tag q) = chainStep K p q := by
    cases p <;> cases q <;> rfl
  let entries (C : Certificate) := C.map fun e => (true, e)
  have hpad : PolyRaw fun z : ℕ × Certificate =>
      (tag none :: entries z.2, entries z.2 ++ [tag none]) := by
    unfold entries
    fun_prop
  have hlinks := hpad.comp PolyRaw.zip
  have htest := PolyRaw.all_comp (p := fun z pq => step z.1 pq.1 pq.2) hlinks (by
    unfold step stepOk lastOk headOk eJob eSteps eTot
    fun_prop)
  refine htest.congr fun z => ?_
  have he : (z.2.map some).map tag = entries z.2 := by rw [List.map_map]; rfl
  have hl : (none :: z.2.map some).map tag = tag none :: entries z.2 := by rw [List.map_cons, he]
  have hr : (z.2.map some ++ [none]).map tag = entries z.2 ++ [tag none] := by
    rw [List.map_append, he]; rfl
  rw [← hl, ← hr, List.zip_map, List.all_map]
  simp only [chainOk, Function.comp_def, Prod.map, hs]

private theorem checkPoly : PolyRaw fun z : F3UnitChainsWeightedCompletionInstance × Certificate =>
    check z.1 z.2 := by
  unfold check
  refine PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.and_comp ?_ ?_) ?_) ?_) ?_
  · simp only [← List.dedup_eq_self]
    fun_prop
  · apply PolyRaw.and_comp (by fun_prop)
    apply PolyRaw.all_comp
    · exact (PolyRaw.snd.pair PolyRaw.fst.fst_comp).comp PolyRaw.zip
    · exact PolyRaw.snd.comp entryPoly
  · exact (PolyRaw.fst.snd_comp.snd_comp.pair PolyRaw.snd).comp chainPoly
  · unfold distinctMachines eJob eM0 eM1 eM2
    fun_prop
  · unfold eStart eComp
    fun_prop

/-! ### Certificate size bound -/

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
    refine le_trans ?_ (show Kw.length + 1 ≤ y by omega)
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hKw] using
      Cslib.Complexity.FramedCNF.length_normalizeNat_le Kw
  have hsmall : ∀ m, m ≤ 3 * w.length → m.size ≤ 3 * y := fun m hm =>
    (size_le_self m).trans (by omega)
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
  have hl := length_bitEncode_list_le (l := certificateOf w S σ) (m := 6 * y ^ 2 + 65 * y + 11)
    (by
      intro e he
      obtain ⟨hj, hs, hc, h0, h1, h2, htot, hml, hms⟩ := hentry e he
      have hM := (list_nat_encode_length_le (eSteps e) y hms).trans (Nat.mul_le_mul_right _ hml)
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      dsimp only [eJob, eStart, eComp, eM0, eM1, eM2, eTot, eSteps] at hj hs hc h0 h1 h2 htot hM
      nlinarith)
  have hlen : (certificateOf w S σ).length ≤ y := by simp [certificateOf]; omega
  have hy1 : 1 ≤ y := by omega
  exact (hl.trans (Nat.mul_le_mul_right _ hlen)).trans (by nlinarith)

/-- **NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsNoWaitWeightedCompletion_mem_NP :
    o3UnitChainsNoWaitWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ O3UnitChainsNoWaitWeightedCompletionFeasible i)
    (check := fun i c => check i c = true) (fun _ h => h.comp Decodable.isSome)
    (fun _ h => h.comp Decodable.isSome) (Polynomial.C 200 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) ⟨_, polyDecodeThen checkPoly.isPolyTime false, fun h => by simp [h]⟩
    (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := F3UnitChainsWeightedCompletionInstance) x <;>
      simp [o3UnitChainsNoWaitWeightedCompletionDec, hx]
  · rintro x ⟨w, chains, K⟩ hx ⟨hwf, hf⟩
    obtain ⟨S, σ, hS, hK, hb⟩ := exists_bounded_schedule hf
    exact ⟨certificateOf w S σ, check_complete hwf hS hK,
      by simpa using length_certificate_le hx hS hK hb⟩

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletion
