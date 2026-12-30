/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.InferredAutomatonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP

/-!
# CONSISTENT FINITE AUTOMATON over a binary alphabet belongs to NP

CONSISTENT FINITE AUTOMATON over the alphabet `{0, 1}` belongs to NP.

INSTANCE: two finite sets `P, N` of binary strings and a positive integer `K`.
QUESTION: is there a deterministic finite automaton `(Q, {0, 1}, δ, q₀, F)` with at most `K`
states that accepts all strings in `P` and rejects all strings in `N`?

Conventions: the problem is the restriction to the alphabet `{0, 1}` of MINIMUM INFERRED FINITE
STATE AUTOMATON (namespace `MinimumInferredFiniteStateAutomaton`). `withBinaryAlphabet` puts the
alphabet size `2` in front of the instance, and that problem's `WellFormed` (every letter is below
`2`, and `0 < K`) and `MinimumInferredFiniteStateAutomatonFeasible` (a Mathlib
`DFA (Fin 2) (Fin K)` accepting `P` and rejecting `N`) are reused unchanged. A DFA with at most
`K` states exists exactly when one with exactly `K` states does, by adding unreachable states;
`K` is positive. The instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`; undecodable bitstrings, and bitstrings that decode to
malformed instances, are no-instances.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary

open MinimumInferredFiniteStateAutomaton

/-! ### Runs given as steps -/

-- A step `(s, a, s')`: from the state `s`, the letter `a` leads to the state `s'`.
private abbrev Step := ℕ × ℕ × ℕ

-- The run of an example: its final state and its steps.
private abbrev RunCert := ℕ × List Step

-- The steps lead from the state `q` to the final state `f`.
private def Chain : ℕ → List Step → ℕ → Prop
  | q, [], f => q = f
  | q, t :: ts, f => t.1 = q ∧ Chain t.2.2 ts f

-- The run of the example `u` from the initial state `q₀`: its letters are those of `u`, its steps
-- chain from `q₀` to its final state, and all its states are below `K`.
private def ExampleOk (K q₀ : ℕ) (u : List ℕ) (r : RunCert) : Prop :=
  r.2.map (·.2.1) = u ∧ Chain q₀ r.2 r.1 ∧ r.1 < K ∧ ∀ t ∈ r.2, t.1 < K ∧ t.2.2 < K

-- Two steps from the same state with the same letter lead to the same state.
private def Functional (R : List RunCert) : Prop :=
  ∀ r ∈ R, ∀ t ∈ r.2, ∀ r' ∈ R, ∀ t' ∈ r'.2, t.1 = t'.1 → t.2.1 = t'.2.1 → t.2.2 = t'.2.2

-- The certificate: an initial state below `K` and, for each string of `P` and of `N`, a run on it,
-- its final state and one step `(s, a, s')` per letter with all states below `K`; its size is
-- polynomial in the length of the input although `K` is written in binary. The runs are together
-- functional, and no final state of a run on `P` is that of a run on `N`.
private def CertOk (P N : List (List ℕ)) (K : ℕ) (c : ℕ × List RunCert × List RunCert) : Prop :=
  c.1 < K ∧ List.Forall₂ (ExampleOk K c.1) P c.2.1 ∧ List.Forall₂ (ExampleOk K c.1) N c.2.2 ∧
    Functional (c.2.1 ++ c.2.2) ∧ ∀ r ∈ c.2.1, ∀ r' ∈ c.2.2, r.1 ≠ r'.1

/-! ### Soundness: an automaton from the steps -/

-- The state after `q` on the letter `a`: that of the first step from `q` on `a`, else `d`.
private def nextState (R : List RunCert) (d q a : ℕ) : ℕ :=
  (((R.flatMap (·.2)).find? fun t => t.1 = q ∧ t.2.1 = a).map (·.2.2)).getD d

private theorem nextState_eq {R : List RunCert} (hR : Functional R) {d : ℕ} {r : RunCert}
    (hr : r ∈ R) {t : Step} (ht : t ∈ r.2) : nextState R d t.1 t.2.1 = t.2.2 := by
  unfold nextState
  cases hf : (R.flatMap (·.2)).find? (fun t' => t'.1 = t.1 ∧ t'.2.1 = t.2.1) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf t (List.mem_flatMap.mpr ⟨r, hr, ht⟩)
    simp at this
  | some t' =>
    obtain ⟨r', hr', ht'⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    exact (hR r' hr' t' ht' r hr t ht hp.1 hp.2).symm ▸ rfl

private theorem nextState_lt {K : ℕ} {R : List RunCert} (hR : ∀ r ∈ R, ∀ t ∈ r.2, t.2.2 < K)
    {d : ℕ} (hd : d < K) (q a : ℕ) : nextState R d q a < K := by
  unfold nextState
  cases hf : (R.flatMap (·.2)).find? (fun t => t.1 = q ∧ t.2.1 = a) with
  | none => exact hd
  | some t =>
    obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
    exact hR r hr t ht

-- The automaton read off the runs: steps as in the runs, start `q₀`, accepting the final states
-- of the runs on `P`.
private def stepsDFA {K : ℕ} (c : ℕ × List RunCert × List RunCert) (h0 : c.1 < K)
    (hR : ∀ r ∈ c.2.1 ++ c.2.2, ∀ t ∈ r.2, t.2.2 < K) : DFA (Fin 2) (Fin K) where
  step q a := ⟨nextState (c.2.1 ++ c.2.2) c.1 q a, nextState_lt hR h0 q a⟩
  start := ⟨c.1, h0⟩
  accept := {q | ∃ r ∈ c.2.1, r.1 = q.val}

private theorem evalFrom_stepsDFA {K : ℕ} {c : ℕ × List RunCert × List RunCert} {h0 : c.1 < K}
    {hR : ∀ r ∈ c.2.1 ++ c.2.2, ∀ t ∈ r.2, t.2.2 < K} (hF : Functional (c.2.1 ++ c.2.2))
    {r : RunCert} (hr : r ∈ c.2.1 ++ c.2.2) :
    ∀ (ts : List Step), (∀ t ∈ ts, t ∈ r.2) → ∀ (q : Fin K) (w : List (Fin 2)),
      w.map Fin.val = ts.map (·.2.1) → Chain q ts r.1 →
      ((stepsDFA c h0 hR).evalFrom q w).val = r.1
  | [], _, q, w, hw, hc => by
    rw [List.map_nil, List.map_eq_nil_iff] at hw
    subst hw
    exact hc
  | t :: ts, hts, q, w, hw, hc => by
    obtain ⟨a, w, rfl⟩ : ∃ a w', w = a :: w' := by
      cases w with
      | nil => simp at hw
      | cons a w => exact ⟨a, w, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hw
    obtain ⟨hq, hc⟩ := hc
    rw [DFA.evalFrom_cons]
    refine evalFrom_stepsDFA hF hr ts (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
      _ w hw.2 ?_
    have hstep : ((stepsDFA c h0 hR).step q a).val = t.2.2 := by
      change nextState _ _ _ _ = _
      rw [← hq, hw.1]
      exact nextState_eq hF hr (hts t (List.mem_cons_self ..))
    rwa [hstep]

private theorem ok_of_forall₂ {K q₀ : ℕ} {S : List (List ℕ)} {R : List RunCert}
    (h : List.Forall₂ (ExampleOk K q₀) S R) {r : RunCert} (hr : r ∈ R) :
    ∃ u ∈ S, ExampleOk K q₀ u r := by
  induction h with
  | nil => simp at hr
  | cons hab _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨u, hu, hok⟩ := ih hr
      exact ⟨u, List.mem_cons_of_mem _ hu, hok⟩

private theorem exists_of_forall₂ {K q₀ : ℕ} {S : List (List ℕ)} {R : List RunCert}
    (h : List.Forall₂ (ExampleOk K q₀) S R) {u : List ℕ} (hu : u ∈ S) :
    ∃ r ∈ R, ExampleOk K q₀ u r := by
  induction h with
  | nil => simp at hu
  | cons hab _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨r, hr, hok⟩ := ih hu
      exact ⟨r, List.mem_cons_of_mem _ hr, hok⟩

private theorem feasible_of_certOk {P N : List (List ℕ)} {K : ℕ}
    {c : ℕ × List RunCert × List RunCert} (hc : CertOk P N K c) :
    MinimumInferredFiniteStateAutomatonFeasible (withBinaryAlphabet (P, N, K)) := by
  obtain ⟨h0, hP, hN, hF, hsep⟩ := hc
  have hR : ∀ r ∈ c.2.1 ++ c.2.2, ∀ t ∈ r.2, t.2.2 < K := by
    intro r hr t ht
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨u, -, hu⟩ := ok_of_forall₂ hP hr
      exact (hu.2.2.2 t ht).2
    · obtain ⟨u, -, hu⟩ := ok_of_forall₂ hN hr
      exact (hu.2.2.2 t ht).2
  have heval : ∀ r : RunCert, r ∈ c.2.1 ++ c.2.2 → ∀ u : List ℕ, ExampleOk K c.1 u r →
      ∀ w : List (Fin 2), w.map Fin.val = u →
        ((stepsDFA c h0 hR).evalFrom (stepsDFA c h0 hR).start w).val = r.1 :=
    fun r hr _ hok w hw => evalFrom_stepsDFA hF hr r.2 (fun _ ht => ht) _ w
      (hw.trans hok.1.symm) hok.2.1
  refine ⟨stepsDFA c h0 hR, fun w hw => ?_, fun w hw hacc => ?_⟩
  · obtain ⟨r, hr, hok⟩ := exists_of_forall₂ hP hw
    exact ⟨r, hr, (heval r (List.mem_append_left _ hr) _ hok w rfl).symm⟩
  · obtain ⟨r', hr', hok'⟩ := exists_of_forall₂ hN hw
    obtain ⟨r, hr, hreq⟩ := hacc
    exact hsep r hr r' hr' (hreq.trans (heval r' (List.mem_append_right _ hr') _ hok' w rfl))

/-! ### Completeness: the runs of an automaton -/

-- The steps of the run of `A` from `q` on `w`.
private def runSteps {K : ℕ} (A : DFA (Fin 2) (Fin K)) : Fin K → List (Fin 2) → List Step
  | _, [] => []
  | q, a :: w => (q.val, a.val, (A.step q a).val) :: runSteps A (A.step q a) w

private theorem runSteps_letters {K : ℕ} (A : DFA (Fin 2) (Fin K)) :
    ∀ (q : Fin K) (w : List (Fin 2)), (runSteps A q w).map (·.2.1) = w.map Fin.val
  | _, [] => rfl
  | q, a :: w => by simp [runSteps, runSteps_letters A (A.step q a) w]

private theorem chain_runSteps {K : ℕ} (A : DFA (Fin 2) (Fin K)) :
    ∀ (q : Fin K) (w : List (Fin 2)), Chain q.val (runSteps A q w) (A.evalFrom q w).val
  | _, [] => rfl
  | q, a :: w => ⟨rfl, by simpa [DFA.evalFrom_cons] using chain_runSteps A (A.step q a) w⟩

private theorem mem_runSteps {K : ℕ} (A : DFA (Fin 2) (Fin K)) :
    ∀ (q : Fin K) (w : List (Fin 2)) (t : Step), t ∈ runSteps A q w →
      ∃ (p : Fin K) (a : Fin 2), t = (p.val, a.val, (A.step p a).val)
  | _, [], _, ht => by simp [runSteps] at ht
  | q, a :: w, t, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨q, a, rfl⟩
    · exact mem_runSteps A (A.step q a) w t ht

-- A letter `0` or `1` as an element of `Fin 2`.
private def toFin2 (a : ℕ) : Fin 2 := ⟨a % 2, Nat.mod_lt _ two_pos⟩

private theorem map_toFin2 {u : List ℕ} (hu : ∀ a ∈ u, a < 2) :
    (u.map toFin2).map Fin.val = u := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id u]
  exact List.map_congr_left fun a ha => Nat.mod_eq_of_lt (hu a ha)

-- The run of `A` on the example `u`.
private def runOf {K : ℕ} (A : DFA (Fin 2) (Fin K)) (u : List ℕ) : RunCert :=
  ((A.evalFrom A.start (u.map toFin2)).val, runSteps A A.start (u.map toFin2))

private theorem exampleOk_runOf {K : ℕ} (A : DFA (Fin 2) (Fin K)) {u : List ℕ}
    (hu : ∀ a ∈ u, a < 2) : ExampleOk K A.start.val u (runOf A u) := by
  refine ⟨(runSteps_letters A _ _).trans (map_toFin2 hu), chain_runSteps A _ _,
    (A.evalFrom _ _).isLt, fun t ht => ?_⟩
  obtain ⟨p, a, rfl⟩ := mem_runSteps A _ _ t ht
  exact ⟨p.isLt, (A.step p a).isLt⟩

private theorem forall₂_runOf {K : ℕ} (A : DFA (Fin 2) (Fin K)) {S : List (List ℕ)}
    (hS : ∀ u ∈ S, ∀ a ∈ u, a < 2) :
    List.Forall₂ (ExampleOk K A.start.val) S (S.map (runOf A)) := by
  induction S with
  | nil => exact List.Forall₂.nil
  | cons u S ih =>
    exact List.Forall₂.cons (exampleOk_runOf A (hS u (List.mem_cons_self ..)))
      (ih fun v hv => hS v (List.mem_cons_of_mem _ hv))

private theorem step_of_mem_runOf {K : ℕ} (A : DFA (Fin 2) (Fin K)) {R : List (List ℕ)}
    {r : RunCert} (hr : r ∈ R.map (runOf A)) {t : Step} (ht : t ∈ r.2) :
    ∃ (p : Fin K) (a : Fin 2), t = (p.val, a.val, (A.step p a).val) := by
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
  exact mem_runSteps A _ _ t ht

private theorem certOk_of_feasible {P N : List (List ℕ)} {K : ℕ}
    (hwf : WellFormed (withBinaryAlphabet (P, N, K)))
    (A : DFA (Fin 2) (Fin K)) (hA : (∀ w : List (Fin 2), w.map Fin.val ∈ P → w ∈ A.accepts) ∧
      ∀ w : List (Fin 2), w.map Fin.val ∈ N → w ∉ A.accepts) :
    CertOk P N K (A.start.val, P.map (runOf A), N.map (runOf A)) := by
  obtain ⟨hP, hN, -⟩ := hwf
  refine ⟨A.start.isLt, forall₂_runOf A hP, forall₂_runOf A hN, ?_, ?_⟩
  · have hstep : ∀ r ∈ P.map (runOf A) ++ N.map (runOf A), ∀ t ∈ r.2,
        ∃ (p : Fin K) (a : Fin 2), t = (p.val, a.val, (A.step p a).val) := by
      intro r hr t ht
      rcases List.mem_append.mp hr with hr | hr
      · exact step_of_mem_runOf A hr ht
      · exact step_of_mem_runOf A hr ht
    intro r hr t ht r' hr' t' ht' h1 h2
    obtain ⟨p, a, rfl⟩ := hstep r hr t ht
    obtain ⟨p', a', rfl⟩ := hstep r' hr' t' ht'
    obtain rfl : p = p' := Fin.ext h1
    obtain rfl : a = a' := Fin.ext h2
    rfl
  · intro r hr r' hr' heq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr'
    have hacc := hA.1 (u.map toFin2) ((map_toFin2 (hP u hu)).symm ▸ hu)
    have hrej := hA.2 (v.map toFin2) ((map_toFin2 (hN v hv)).symm ▸ hv)
    have hsame : A.evalFrom A.start (u.map toFin2) = A.evalFrom A.start (v.map toFin2) :=
      Fin.ext heq
    exact hrej (by rw [DFA.mem_accepts, DFA.eval, ← hsame]; exact hacc)

/-! ### The verifier on raw bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification.Top (decode_delimit_append)
open MaximumWeightConnectedSubgraph (frames_of_decode)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private abbrev Word := List Bool

-- The fields of a raw step `(s, a, s')`.
private def sPrev (t : Word) : ℕ := decodeNat (firstFrame t)
private def sLetter (t : Word) : ℕ := decodeNat (firstFrame (afterFrame t))
private def sNext (t : Word) : ℕ := decodeNat (afterFrame (afterFrame t))

-- The raw step `(q, 0, q)`.
private def loopStep (q : Word) : Word := delimit q ++ (delimit [] ++ q)

-- Every letter of every string is `0` or `1`.
private def lettersOk (S : Word) : Bool :=
  allF (fun _ u => allF (fun _ a => decide (decodeNat a < 2)) [] u) [] S

-- The example `u` against its run `r`; the context `c` holds `q₀` and then `K`.
private def exampleOk (c u r : Word) : Bool :=
  all2 (fun _ a t => decide (decodeNat a = sLetter t)) [] u (afterFrame r) &&
    all2 (fun _ t t' => decide (sNext t = sPrev t')) []
      (delimit (loopStep (firstFrame c)) ++ afterFrame r)
      (afterFrame r ++ delimit (loopStep (firstFrame r))) &&
    decide (decodeNat (firstFrame r) < decodeNat (afterFrame c)) &&
    allF (fun K t => decide (sPrev t < decodeNat K) && decide (sNext t < decodeNat K))
      (afterFrame c) (afterFrame r)

-- Two steps from the same state with the same letter lead to the same state.
private def stepPairOk (t t' : Word) : Bool :=
  !(decide (sPrev t = sPrev t') && decide (sLetter t = sLetter t')) ||
    decide (sNext t = sNext t')

-- Every step of every run against every step of every run.
private def functional (R : Word) : Bool :=
  allF (fun R r => allF (fun R t => allF (fun t r' => allF stepPairOk t (afterFrame r')) t R)
    R (afterFrame r)) R R

-- No final state of a run on `P` is that of a run on `N`.
private def separated (RP RN : Word) : Bool :=
  allF (fun RN r => allF (fun f r' => !decide (decodeNat f = decodeNat (firstFrame r')))
    (firstFrame r) RN) RN RP

private def verify (q : Word × Word) : Bool :=
  let K := afterFrame (afterFrame q.1)
  let RP := firstFrame (afterFrame q.2)
  let RN := afterFrame (afterFrame q.2)
  let c := delimit (firstFrame q.2) ++ K
  (bitDecode (α := ConsistentFiniteAutomatonBinaryInstance) q.1).isSome &&
    (bitDecode (α := ℕ × List RunCert × List RunCert) q.2).isSome &&
    lettersOk (firstFrame q.1) && lettersOk (firstFrame (afterFrame q.1)) &&
    decide (0 < decodeNat K) && decide (decodeNat (firstFrame q.2) < decodeNat K) &&
    all2 exampleOk c (firstFrame q.1) RP && all2 exampleOk c (firstFrame (afterFrame q.1)) RN &&
    functional (RP ++ RN) && separated RP RN

/-! ### Polynomial time -/

private theorem polyLoopStep {q : Word → Word} (hq : IsPolyTime q) :
    IsPolyTime fun s => loopStep (q s) :=
  polyAppend (hq.comp polyDelimit) (polyAppend (polyConst (delimit [])) hq)

private theorem polyLettersOk {S : Word → Word} (hS : IsPolyTime S) :
    IsPolyTime fun s => lettersOk (S s) := by
  have h2 : IsPolyTime fun s => decide (decodeNat (afterFrame s) < 2) := by
    simpa [Computability.decode_encodeNat] using
      polyNatLt polyAfterFrame (polyConst (Computability.encodeNat 2))
  exact polyAllF (P := fun _ u => allF (fun _ a => decide (decodeNat a < 2)) [] u)
    (polyAllF (P := fun _ a => decide (decodeNat a < 2)) h2 (polyConst []) polyAfterFrame)
    (polyConst []) hS

private theorem polyExampleOk {C U R : Word → Word} (hC : IsPolyTime C) (hU : IsPolyTime U)
    (hR : IsPolyTime R) : IsPolyTime fun s => exampleOk (C s) (U s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have h1 : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) =
      sLetter (afterFrame (afterFrame s))) :=
    polyNatEq (A.comp F) (((A.comp A).comp A).comp F)
  have h2 : IsPolyTime fun s => decide (sNext (firstFrame (afterFrame s)) =
      sPrev (afterFrame (afterFrame s))) :=
    polyNatEq (((A.comp F).comp A).comp A) ((A.comp A).comp F)
  have h3 : IsPolyTime fun s => decide (sPrev (afterFrame s) < decodeNat (firstFrame s)) &&
      decide (sNext (afterFrame s) < decodeNat (firstFrame s)) :=
    combine Bool.and (polyNatLt (A.comp F) F) (polyNatLt ((A.comp A).comp A) F)
  have hsteps := hR.comp A
  have c1 := polyAll2 (P := fun _ a t => decide (decodeNat a = sLetter t)) h1 (polyConst []) hU
    hsteps
  have c2 := polyAll2 (P := fun _ t t' => decide (sNext t = sPrev t')) h2 (polyConst [])
    (polyAppend ((polyLoopStep (hC.comp F)).comp polyDelimit) hsteps)
    (polyAppend hsteps ((polyLoopStep (hR.comp F)).comp polyDelimit))
  have c3 := polyNatLt (hR.comp F) (hC.comp A)
  have c4 := polyAllF (P := fun K t => decide (sPrev t < decodeNat K) &&
    decide (sNext t < decodeNat K)) h3 (hC.comp A) hsteps
  exact combine Bool.and (combine Bool.and (combine Bool.and c1 c2) c3) c4

private theorem polyFunctional {X : Word → Word} (hX : IsPolyTime X) :
    IsPolyTime fun s => functional (X s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hStep : IsPolyTime fun s => stepPairOk (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.and (polyNatEq (F.comp F) (A.comp F))
      (polyNatEq ((F.comp A).comp F) ((A.comp A).comp F))))
      (polyNatEq ((F.comp A).comp A) ((A.comp A).comp A))
  have hL3 := polyAllF (P := stepPairOk) hStep F (A.comp A)
  have hL2 := polyAllF (P := fun t r' => allF stepPairOk t (afterFrame r')) hL3 A F
  have hL1 := polyAllF (P := fun R t =>
    allF (fun t r' => allF stepPairOk t (afterFrame r')) t R) hL2 F (A.comp A)
  exact polyAllF (P := fun R r => allF (fun R t =>
    allF (fun t r' => allF stepPairOk t (afterFrame r')) t R) R (afterFrame r)) hL1 hX hX

private theorem polySeparated {X Y : Word → Word} (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => separated (X s) (Y s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hS2 : IsPolyTime fun s =>
      !decide (decodeNat (firstFrame s) = decodeNat (firstFrame (afterFrame s))) :=
    polyNotB (polyNatEq F (A.comp F))
  have hS1 := polyAllF (P := fun f r' => !decide (decodeNat f = decodeNat (firstFrame r'))) hS2
    (A.comp F) F
  exact polyAllF (P := fun RN r => allF (fun f r' =>
    !decide (decodeNat f = decodeNat (firstFrame r'))) (firstFrame r) RN) hS1 hY hX

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := F.comp unframe
  have hw := A.comp unframe
  have hK := (hx.comp A).comp A
  have hRP := (hw.comp A).comp F
  have hRN := (hw.comp A).comp A
  have hc := polyAppend ((hw.comp F).comp polyDelimit) hK
  have inst := polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      polyDecodable_nat)
  have runs := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  have cert := polyDecodable_prod polyDecodable_nat (polyDecodable_prod runs runs)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (inst _ hx) (cert _ hw)) (polyLettersOk (hx.comp F))) (polyLettersOk ((hx.comp A).comp F)))
      (polyNatLt (polyConst []) hK)) (polyNatLt (hw.comp F) hK))
      (polyAll2 (P := exampleOk) (polyExampleOk F (A.comp F) (A.comp A)) hc (hx.comp F) hRP))
      (polyAll2 (P := exampleOk) (polyExampleOk F (A.comp F) (A.comp A)) hc ((hx.comp A).comp F)
        hRN)) (polyFunctional (polyAppend hRP hRN))) (polySeparated hRP hRN)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rfl

/-! ### What the verifier checks -/

private theorem step_fields {t : Word} {s : Step} (h : bitDecode t = some s) :
    sPrev t = s.1 ∧ sLetter t = s.2.1 ∧ sNext t = s.2.2 := by
  obtain ⟨h1, h23⟩ := decode_pair_fields h
  obtain ⟨h2, h3⟩ := decode_pair_fields h23
  exact ⟨Option.some.inj h1, Option.some.inj h2, Option.some.inj h3⟩

private theorem decode_loopStep (q : Word) :
    bitDecode (α := Step) (loopStep q) = some (decodeNat q, 0, decodeNat q) := by
  change bitDecode (α := ℕ × ℕ × ℕ) (delimit q ++ (delimit [] ++ q)) = _
  rw [decode_delimit_append, decode_delimit_append]
  rfl

private theorem letters_iff (us : List ℕ) (s : List Step) :
    (us.length = s.length ∧ ∀ p ∈ us.zip s, p.1 = p.2.2.1) ↔ s.map (·.2.1) = us := by
  induction us generalizing s with
  | nil => cases s <;> simp
  | cons a us ih =>
    cases s with
    | nil => simp
    | cons t s =>
      simp only [List.length_cons, add_left_inj, List.zip_cons_cons, List.mem_cons,
        forall_eq_or_imp, List.map_cons, List.cons.injEq]
      rw [← ih s]
      constructor
      · rintro ⟨hl, ha, hr⟩
        exact ⟨ha.symm, hl, hr⟩
      · rintro ⟨ha, hl, hr⟩
        exact ⟨hl, ha.symm, hr⟩

private theorem chain_aux (s : List Step) (h e : Step) :
    (∀ p ∈ (h :: s).zip (s ++ [e]), p.1.2.2 = p.2.1) ↔ Chain h.2.2 s e.1 := by
  induction s generalizing h with
  | nil => simp [Chain]
  | cons t s ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, Chain]
    rw [ih t, eq_comm]

private theorem exampleOk_iff {cw u r : Word} {K q₀ : ℕ} {us : List ℕ} {rc : RunCert}
    (hq : decodeNat (firstFrame cw) = q₀) (hK : decodeNat (afterFrame cw) = K)
    (hu : bitDecode (α := List ℕ) u = some us) (hr : bitDecode (α := RunCert) r = some rc) :
    exampleOk cw u r = true ↔ ExampleOk K q₀ us rc := by
  obtain ⟨hf, hs⟩ := decode_pair_fields hr
  have c1 := all2_decode (P := fun _ a t => decide (decodeNat a = sLetter t))
    (Q := fun a (t : Step) => decide (a = t.2.1)) (c := []) hu hs
    (fun _ _ _ _ hx hy => by rw [Option.some.inj hx, (step_fields hy).2.1])
  have hcat : ∀ {x y : Word} {as bs : List Step}, bitDecode (α := List Step) x = some as →
      bitDecode (α := List Step) y = some bs →
        bitDecode (α := List Step) (x ++ y) = some (as ++ bs) := by
    intro x y as bs hx hy
    obtain ⟨xs, rfl, hxs⟩ := frames_of_decode hx
    obtain ⟨ys, rfl, hys⟩ := frames_of_decode hy
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit,
      Option.bind_some, List.mapM_append, List.mapM_eq_some_iff_forall₂.mpr hxs,
      List.mapM_eq_some_iff_forall₂.mpr hys]
    rfl
  have hone (q : Word) : bitDecode (α := List Step) (delimit (loopStep q)) =
      some [(decodeNat q, 0, decodeNat q)] := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [show delimit (loopStep q) = ([loopStep q].map delimit).flatten by simp,
      undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_cons, decode_loopStep]
    rfl
  have c2 := all2_decode (P := fun _ t t' => decide (sNext t = sPrev t'))
    (Q := fun (t t' : Step) => decide (t.2.2 = t'.1)) (c := [])
    (hcat (hone (firstFrame cw)) hs) (hcat hs (hone (firstFrame r)))
    (fun _ _ _ _ hx hy => by rw [(step_fields hx).2.2, (step_fields hy).1])
  have c4 := allF_decode (P := fun K t => decide (sPrev t < decodeNat K) &&
      decide (sNext t < decodeNat K))
    (Q := fun t : Step => decide (t.1 < K) && decide (t.2.2 < K)) (c := afterFrame cw) hs
    (fun _ _ hb => by rw [(step_fields hb).1, (step_fields hb).2.2, hK])
  rw [exampleOk, c1, c2, c4]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.some.inj hf, hK, hq,
    List.singleton_append, List.length_cons, List.length_append]
  rw [letters_iff, chain_aux rc.2 (q₀, 0, q₀) (rc.1, 0, rc.1)]
  simp only [ExampleOk, and_assoc, List.length_nil, zero_add, true_and]

private theorem lettersOk_iff {S : Word} {Ss : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) S = some Ss) :
    lettersOk S = true ↔ ∀ u ∈ Ss, ∀ a ∈ u, a < 2 := by
  rw [lettersOk, allF_decode (P := fun _ u => allF (fun _ a => decide (decodeNat a < 2)) [] u)
    (c := []) (Q := fun u : List ℕ => u.all fun a => decide (a < 2)) h
    (fun _ _ hb => allF_decode (P := fun _ a => decide (decodeNat a < 2)) (c := [])
      (Q := fun a : ℕ => decide (a < 2)) hb (fun _ _ hb' => by rw [Option.some.inj hb']))]
  simp [List.all_eq_true]

-- The functionality test on two decoded steps.
private def stepPairQ (t t' : Step) : Bool :=
  !(decide (t.1 = t'.1) && decide (t.2.1 = t'.2.1)) || decide (t.2.2 = t'.2.2)

private theorem stepPairQ_iff (t t' : Step) :
    stepPairQ t t' = true ↔ (t.1 = t'.1 → t.2.1 = t'.2.1 → t.2.2 = t'.2.2) := by
  unfold stepPairQ
  by_cases h1 : t.1 = t'.1 <;> by_cases h2 : t.2.1 = t'.2.1 <;> simp [h1, h2]

private theorem functional_iff {R : Word} {Rs : List RunCert}
    (h : bitDecode (α := List RunCert) R = some Rs) : functional R = true ↔ Functional Rs := by
  have l4 : ∀ {t : Word} {ts : Step}, bitDecode t = some ts → ∀ {x : Word} {xs : List Step},
      bitDecode x = some xs → allF stepPairOk t x = xs.all (stepPairQ ts) := by
    intro t ts ht x xs hx
    refine allF_decode hx fun b a hb => ?_
    obtain ⟨p1, l1, n1⟩ := step_fields ht
    obtain ⟨p2, l2, n2⟩ := step_fields hb
    simp only [stepPairOk, stepPairQ, p1, l1, n1, p2, l2, n2]
  have l3 : ∀ {t : Word} {ts : Step}, bitDecode t = some ts →
      allF (fun t r' => allF stepPairOk t (afterFrame r')) t R =
        Rs.all (fun r' => r'.2.all (stepPairQ ts)) :=
    fun ht => allF_decode h fun _ _ hb => l4 ht (decode_pair_fields hb).2
  have l2 : ∀ {x : Word} {xs : List Step}, bitDecode x = some xs →
      allF (fun R t => allF (fun t r' => allF stepPairOk t (afterFrame r')) t R) R x =
        xs.all (fun ts => Rs.all (fun r' => r'.2.all (stepPairQ ts))) :=
    fun hx => allF_decode hx fun _ _ hb => l3 hb
  rw [functional, allF_decode (P := fun R r => allF (fun R t =>
    allF (fun t r' => allF stepPairOk t (afterFrame r')) t R) R (afterFrame r)) (c := R)
    (Q := fun r : RunCert => r.2.all (fun ts => Rs.all (fun r' => r'.2.all (stepPairQ ts)))) h
    fun _ _ hb => l2 (decode_pair_fields hb).2]
  simp only [List.all_eq_true, stepPairQ_iff, Functional]

private theorem separated_iff {RP RN : Word} {Ps Ns : List RunCert}
    (hP : bitDecode (α := List RunCert) RP = some Ps)
    (hN : bitDecode (α := List RunCert) RN = some Ns) :
    separated RP RN = true ↔ ∀ r ∈ Ps, ∀ r' ∈ Ns, r.1 ≠ r'.1 := by
  rw [separated, allF_decode (P := fun RN r => allF (fun f r' =>
    !decide (decodeNat f = decodeNat (firstFrame r'))) (firstFrame r) RN) (c := RN)
    (Q := fun r : RunCert => Ns.all fun r' => !decide (r.1 = r'.1)) hP
    (fun b _ hb => allF_decode (P := fun f r' => !decide (decodeNat f = decodeNat (firstFrame r')))
      (c := firstFrame b) hN (fun _ _ hb' => by
        rw [Option.some.inj (decode_pair_fields hb).1,
          Option.some.inj (decode_pair_fields hb').1]))]
  simp [List.all_eq_true]

private theorem verify_iff {x w : Word} {P N : List (List ℕ)} {K : ℕ}
    (hx : bitDecode (α := ConsistentFiniteAutomatonBinaryInstance) x = some (P, N, K)) :
    verify (x, w) = true ↔ ∃ c : ℕ × List RunCert × List RunCert, bitDecode w = some c ∧
      WellFormed (withBinaryAlphabet (P, N, K)) ∧ CertOk P N K c := by
  classical
  obtain ⟨hP, hNK⟩ := decode_pair_fields hx
  obtain ⟨hN, hK⟩ := decode_pair_fields hNK
  cases hw : bitDecode (α := ℕ × List RunCert × List RunCert) w with
  | none => simp [verify, hw]
  | some c =>
    obtain ⟨q₀, Ps, Ns⟩ := c
    obtain ⟨hq, hR⟩ := decode_pair_fields hw
    obtain ⟨hPs, hNs⟩ := decode_pair_fields hR
    have hcat : bitDecode (α := List RunCert)
        (firstFrame (afterFrame w) ++ afterFrame (afterFrame w)) = some (Ps ++ Ns) := by
      obtain ⟨xs, hx, hxs⟩ := frames_of_decode hPs
      obtain ⟨ys, hy, hys⟩ := frames_of_decode hNs
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [hx, hy, ← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit,
        Option.bind_some, List.mapM_append, List.mapM_eq_some_iff_forall₂.mpr hxs,
        List.mapM_eq_some_iff_forall₂.mpr hys]
      rfl
    have hex : ∀ {S : Word} {Ss : List (List ℕ)} {R : Word} {Rs : List RunCert},
        bitDecode S = some Ss → bitDecode R = some Rs →
        (all2 exampleOk (delimit (firstFrame w) ++ afterFrame (afterFrame x)) S R = true ↔
          List.Forall₂ (ExampleOk K q₀) Ss Rs) := by
      intro S Ss R Rs hS hR'
      rw [all2_decode (Q := fun u r => decide (ExampleOk K q₀ u r)) hS hR'
        (fun _ _ _ _ hu hr => by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          exact exampleOk_iff (by rw [firstFrame_delimit, Option.some.inj hq])
            (by rw [afterFrame_delimit, Option.some.inj hK]) hu hr), List.forall₂_iff_zip]
      simp [List.all_eq_true]
    simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
      lettersOk_iff hP, lettersOk_iff hN, decide_eq_true_eq, Option.some.inj hK,
      Option.some.inj hq, hex hP hPs, hex hN hNs, functional_iff hcat,
      separated_iff hPs hNs,
      Option.some.injEq, exists_eq_left', WellFormed, CertOk]
    tauto

/-! ### The size of the certificate -/

private theorem step_encode_le {K M : ℕ} (hK : K.size ≤ M) {t : Step} (h1 : t.1 < K)
    (h2 : t.2.1 < 2) (h3 : t.2.2 < K) : (bitEncode t).length ≤ 3 * M + 4 := by
  have s1 := (Nat.size_le_size h1.le).trans hK
  have s3 := (Nat.size_le_size h3.le).trans hK
  have s2 : t.2.1.size ≤ 1 := Nat.size_le.mpr (by simpa using h2)
  change (delimit (bitEncode t.1) ++ (delimit (bitEncode t.2.1) ++ bitEncode t.2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem run_encode_le {K M : ℕ} (hK : K.size ≤ M) (A : DFA (Fin 2) (Fin K))
    {u : List ℕ} (hu : ∀ a ∈ u, a < 2) :
    (bitEncode (runOf A u)).length ≤ 2 * M + 1 + u.length * (6 * M + 9) := by
  obtain ⟨hl, -, hf, hs⟩ := exampleOk_runOf A hu
  have hlen : (runOf A u).2.length = u.length := by
    simpa only [List.length_map] using congrArg List.length hl
  have hsteps := length_encode_list_le (runOf A u).2 (3 * M + 4) fun t ht => by
    obtain ⟨p, a, rfl⟩ := mem_runSteps A _ _ t ht
    exact step_encode_le hK p.isLt a.isLt (A.step p a).isLt
  have hfs := (Nat.size_le_size hf.le).trans hK
  change (delimit (bitEncode (runOf A u).1) ++ bitEncode (runOf A u).2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, hlen] at *
  rw [hlen] at hsteps
  nlinarith

private theorem runs_encode_le {K M : ℕ} (hK : K.size ≤ M) (A : DFA (Fin 2) (Fin K)) :
    ∀ S : List (List ℕ), (∀ u ∈ S, ∀ a ∈ u, a < 2) →
      (bitEncode (S.map (runOf A))).length ≤
        S.length * (4 * M + 3) + (S.map List.length).sum * (12 * M + 18)
  | [], _ => by simp; rfl
  | u :: S, hS => by
    change (delimit (bitEncode (runOf A u)) ++ bitEncode (S.map (runOf A))).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, List.map_cons, List.sum_cons]
    have hu := run_encode_le hK A (hS u (List.mem_cons_self ..))
    have ih := runs_encode_le hK A S fun v hv => hS v (List.mem_cons_of_mem _ hv)
    nlinarith

private theorem cert_encode_le {x : Word} {P N : List (List ℕ)} {K : ℕ}
    (hx : bitDecode (α := ConsistentFiniteAutomatonBinaryInstance) x = some (P, N, K))
    (hwf : WellFormed (withBinaryAlphabet (P, N, K))) (A : DFA (Fin 2) (Fin K)) :
    (bitEncode (A.start.val, P.map (runOf A), N.map (runOf A))).length ≤
      115 * (x.length + 1) ^ 2 := by
  obtain ⟨hPl, hNl, -⟩ := hwf
  obtain ⟨hP, hNK⟩ := decode_pair_fields hx
  obtain ⟨hN, hK⟩ := decode_pair_fields hNK
  set M := x.length + 1 with hM
  have lenP := length_afterFrame_le x
  have lenN := length_afterFrame_le (afterFrame x)
  have hKs : K.size ≤ M := by
    have := size_decodeNat_le (afterFrame (afterFrame x))
    rw [Option.some.inj hK] at this
    omega
  have hPx : (firstFrame x).length ≤ x.length := by
    have := length_frames x
    omega
  have hNx : (firstFrame (afterFrame x)).length ≤ x.length := by
    have := length_frames (afterFrame x)
    omega
  have sumP := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hP
  have sumN := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hN
  have cntP := decoded_list_length_le hP
  have cntN := decoded_list_length_le hN
  have eP := runs_encode_le hKs A P hPl
  have eN := runs_encode_le hKs A N hNl
  have hq := (Nat.size_le_size A.start.isLt.le).trans hKs
  change (delimit (bitEncode A.start.val) ++ (delimit (bitEncode (P.map (runOf A))) ++
    bitEncode (N.map (runOf A)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hPM : P.length ≤ M := by omega
  have hNM : N.length ≤ M := by omega
  have hsP : (P.map List.length).sum ≤ M := by omega
  have hsN : (N.map List.length).sum ≤ M := by omega
  have e1 : P.length * (4 * M + 3) ≤ M * (4 * M + 3) := Nat.mul_le_mul_right _ hPM
  have e2 : (P.map List.length).sum * (12 * M + 18) ≤ M * (12 * M + 18) :=
    Nat.mul_le_mul_right _ hsP
  have e3 : N.length * (4 * M + 3) ≤ M * (4 * M + 3) := Nat.mul_le_mul_right _ hNM
  have e4 : (N.map List.length).sum * (12 * M + 18) ≤ M * (12 * M + 18) :=
    Nat.mul_le_mul_right _ hsN
  have hM1 : 1 ≤ M := by omega
  nlinarith

/-- **CONSISTENT FINITE AUTOMATON over a binary alphabet belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem consistentFiniteAutomatonBinary_mem_NP :
    consistentFiniteAutomatonBinaryDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 115 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConsistentFiniteAutomatonBinaryInstance) x with
  | none => simp [consistentFiniteAutomatonBinaryDec, hx, verify]
  | some i =>
    obtain ⟨P, N, K⟩ := i
    simp only [consistentFiniteAutomatonBinaryDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, A, hA⟩
      refine ⟨bitEncode (A.start.val, P.map (runOf A), N.map (runOf A)), ?_,
        (verify_iff hx).mpr ⟨_, bitDecode_bitEncode _, hwf, certOk_of_feasible hwf A hA⟩⟩
      simpa using cert_encode_le hx hwf A
    · rintro ⟨w, -, hv⟩
      obtain ⟨c, -, hwf, hc⟩ := (verify_iff hx).mp hv
      exact ⟨hwf, feasible_of_certOk hc⟩

end MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary
