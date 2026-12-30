/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.InferredAutomatonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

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

-- The initial state and the runs on the positive and negative samples, respectively.
private abbrev Cert := ℕ × List RunCert × List RunCert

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

-- Each sample must have a run from the common initial state, with all states below `K`.
-- The runs must agree on transitions, and no positive and negative runs may end in the same state.
private def CertOk (P N : List (List ℕ)) (K : ℕ) (c : Cert) : Prop :=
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
private def stepsDFA {K : ℕ} (c : Cert) (h0 : c.1 < K)
    (hR : ∀ r ∈ c.2.1 ++ c.2.2, ∀ t ∈ r.2, t.2.2 < K) : DFA (Fin 2) (Fin K) where
  step q a := ⟨nextState (c.2.1 ++ c.2.2) c.1 q a, nextState_lt hR h0 q a⟩
  start := ⟨c.1, h0⟩
  accept := {q | ∃ r ∈ c.2.1, r.1 = q.val}

private theorem evalFrom_stepsDFA {K : ℕ} {c : Cert} {h0 : c.1 < K}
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
    {c : Cert} (hc : CertOk P N K c) :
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

/-! ### The verifier on decoded instances and runs -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The source states followed by the final state must match the initial state followed by
-- the target states. For an empty word this checks that the two endpoints agree.
private theorem chain_iff (q f : ℕ) (ts : List Step) :
    ts.map (·.1) ++ [f] = q :: ts.map (·.2.2) ↔ Chain q ts f := by
  induction ts generalizing q with
  | nil => simp [Chain, eq_comm]
  | cons t ts ih => simp only [List.map_cons, List.cons_append, List.cons.injEq, ih, Chain]

private def checkRuns (K q₀ : ℕ) (S : List (List ℕ)) (R : List RunCert) : Bool :=
  decide (S.length = R.length) && (S.zip R).all fun p =>
    let r := p.2
    decide (r.2.map (·.2.1) = p.1) && decide (r.2.map (·.1) ++ [r.1] = q₀ :: r.2.map (·.2.2)) &&
      decide (r.1 < K) && r.2.all fun t => decide (t.1 < K) && decide (t.2.2 < K)

private theorem checkRuns_iff (K q₀ : ℕ) (S : List (List ℕ)) (R : List RunCert) :
    checkRuns K q₀ S R = true ↔ List.Forall₂ (ExampleOk K q₀) S R := by
  simp only [checkRuns, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, chain_iff,
    List.forall₂_iff_zip, Prod.forall, ExampleOk, and_assoc]

-- The functionality test on two decoded steps.
private def stepPairQ (t t' : Step) : Bool :=
  !(decide (t.1 = t'.1) && decide (t.2.1 = t'.2.1)) || decide (t.2.2 = t'.2.2)

private theorem stepPairQ_iff (t t' : Step) :
    stepPairQ t t' = true ↔ (t.1 = t'.1 → t.2.1 = t'.2.1 → t.2.2 = t'.2.2) := by
  unfold stepPairQ
  by_cases h1 : t.1 = t'.1 <;> by_cases h2 : t.2.1 = t'.2.1 <;> simp [h1, h2]

private def check (i : ConsistentFiniteAutomatonBinaryInstance) (c : Cert) : Bool :=
  let R := c.2.1 ++ c.2.2
  (i.1.all fun u => u.all fun a => decide (a < 2)) &&
    (i.2.1.all fun u => u.all fun a => decide (a < 2)) &&
    decide (0 < i.2.2) && decide (c.1 < i.2.2) &&
    checkRuns i.2.2 c.1 i.1 c.2.1 && checkRuns i.2.2 c.1 i.2.1 c.2.2 &&
    (R.all fun r => r.2.all fun t => R.all fun r' => r'.2.all fun t' => stepPairQ t t') &&
    c.2.1.all fun r => c.2.2.all fun r' => !decide (r.1 = r'.1)

private theorem check_iff (i : ConsistentFiniteAutomatonBinaryInstance) (c : Cert) :
    check i c = true ↔ WellFormed (withBinaryAlphabet i) ∧ CertOk i.1 i.2.1 i.2.2 c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, checkRuns_iff,
    stepPairQ_iff, Bool.not_eq_true', decide_eq_false_iff_not, WellFormed, CertOk, Functional,
    and_assoc]

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : ConsistentFiniteAutomatonBinaryInstance × Cert => check z.1 z.2) := by
  simp only [check, checkRuns, stepPairQ]
  fun_prop

/-! ### Encoded length of the runs constructed from an automaton -/

private theorem step_encode_le {K : ℕ} {t : Step} (h1 : t.1 < K) (h2 : t.2.1 < 2)
    (h3 : t.2.2 < K) : (bitEncode t).length ≤ 3 * K.size + 4 := by
  have s1 := Nat.size_le_size h1.le
  have s3 := Nat.size_le_size h3.le
  have s2 : t.2.1.size ≤ 1 := Nat.size_le.mpr (by simpa using h2)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem run_encode_le {K : ℕ} (A : DFA (Fin 2) (Fin K)) (u : List ℕ) :
    (bitEncode (runOf A u)).length ≤ 2 * K.size + 1 + u.length * (6 * K.size + 9) := by
  have hlen : (runOf A u).2.length = u.length := by
    simpa only [runOf, List.length_map] using
      congrArg List.length (runSteps_letters A A.start (u.map toFin2))
  have hsteps := PolyRaw.length_encode_list_le (runOf A u).2 (3 * K.size + 4) fun t ht => by
    obtain ⟨p, a, rfl⟩ := mem_runSteps A _ _ t ht
    exact step_encode_le p.isLt a.isLt (A.step p a).isLt
  have hf : (runOf A u).1.size ≤ K.size :=
    Nat.size_le_size (A.evalFrom A.start (u.map toFin2)).isLt.le
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  rw [hlen] at hsteps
  nlinarith

private theorem runs_encode_le {K : ℕ} (A : DFA (Fin 2) (Fin K)) (S : List (List ℕ)) :
    (bitEncode (S.map (runOf A))).length ≤ (bitEncode S).length * (6 * K.size + 9) := by
  induction S with
  | nil => simp [PolyRaw.encode_nil]
  | cons u S ih =>
    simp only [List.map_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
    have hu := run_encode_le A u
    nlinarith [Nat.mul_le_mul_right (6 * K.size + 9) (PolyRaw.length_le_encode_list u)]

private theorem cert_encode_le {K : ℕ} (P N : List (List ℕ)) (A : DFA (Fin 2) (Fin K)) :
    (bitEncode (A.start.val, P.map (runOf A), N.map (runOf A))).length ≤
      (bitEncode (P, N, K)).length * (6 * (bitEncode (P, N, K)).length + 9) := by
  have hq := Nat.size_le_size A.start.isLt.le
  have hP := runs_encode_le A P
  have hN := runs_encode_le A N
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **CONSISTENT FINITE AUTOMATON over a binary alphabet belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem consistentFiniteAutomatonBinary_mem_NP :
    consistentFiniteAutomatonBinaryDec ∈ Cslib.Complexity.NP := by
  have hS := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hS' := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hR := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
  have hR' := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed (withBinaryAlphabet i) ∧
      MinimumInferredFiniteStateAutomatonFeasible (withBinaryAlphabet i))
    (polyCanonical_prod hS (polyCanonical_prod hS polyCanonical_nat))
    (polyDecodable_prod hS' (polyDecodable_prod hS' polyDecodable_nat))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hR hR))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hR' hR'))
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 9)) ?_
  · intro x
    cases hx : bitDecode (α := ConsistentFiniteAutomatonBinaryInstance) x <;>
      simp [consistentFiniteAutomatonBinaryDec, hx]
  · rintro ⟨P, N, K⟩ c hc
    obtain ⟨hwf, hok⟩ := (check_iff _ _).mp hc
    exact ⟨hwf, feasible_of_certOk hok⟩
  · rintro ⟨P, N, K⟩ ⟨hwf, A, hA⟩
    refine ⟨(A.start.val, P.map (runOf A), N.map (runOf A)),
      (check_iff _ _).mpr ⟨hwf, certOk_of_feasible hwf A hA⟩, ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      using cert_encode_le P N A

end MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary
