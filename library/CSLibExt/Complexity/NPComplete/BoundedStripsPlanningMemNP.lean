/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BOUNDED STRIPS PLANNING (plan length in unary) belongs to NP
-/
module

public import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# BOUNDED STRIPS PLANNING (plan length in unary) belongs to NP

A certificate lists the states `S₀, S₁, …, S_k` of a run of exactly `k` steps, where `k` is the
unary bound, each state `Sₜ` together with the step `sₜ` taken from it. A step `(true, j)` applies
the operator at position `j` of `O` and a step `(false, j)` does nothing, so that a solution of at
most `k` operators fills `k` steps; the step stored with `S_k` is not read. States are lists of
conditions, compared as sets. The check `check i T` asks that the instance is well formed, that
there are `k + 1` states, that `S₀` has the conditions of `I`, that each step takes `Sₜ` to
`Sₜ₊₁`, and that `S_k` is a goal state. Conditions are only compared, never enumerated, so the
certificate stays short when `N` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  solution of at most `k` operators (its real steps), and a well-formed instance with a solution
  of at most `k` operators passes the certificate of the states that the solution, padded with
  steps that do nothing, passes through, which has at most `9 (|x| + 1)³` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. Consecutive states are read in lockstep from the certificate and from its tail,
  the tail closed by an empty frame that marks the last state.
* `boundedStripsPlanning_mem_NP`: BOUNDED STRIPS PLANNING (plan length in unary) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- A step: `(true, j)` applies the operator at position `j`, and `(false, j)` does nothing. -/
private abbrev Step := Bool × ℕ

/-- A state, listed as its conditions, with the step taken from it. -/
private abbrev Frame := List ℕ × Step

/-- The certificate: the states `S₀, …, S_k`, each with the step taken from it. -/
private abbrev Certificate := List Frame

/-- `pos` and `neg` form a satisfiable conjunction over `{0, …, N - 1}`. -/
private def satOk (N : ℕ) (pos neg : List ℕ) : Bool :=
  pos.all (fun p => decide (p < N)) && neg.all (fun p => decide (p < N)) &&
    pos.all fun p => !decide (p ∈ neg)

/-- The `Pre` and `Post` of an operator are satisfiable conjunctions over `{0, …, N - 1}`. -/
private def opOk (N : ℕ) (o : Operator) : Bool := satOk N o.1 o.2.1 && satOk N o.2.2.1 o.2.2.2

/-- The well-formedness check. -/
private def wfOk (i : BoundedStripsPlanningInstance) : Bool :=
  i.2.1.all (opOk i.1) && i.2.2.1.all (fun p => decide (p < i.1)) &&
    satOk i.1 i.2.2.2.1.1 i.2.2.2.1.2 && i.2.2.2.2.all id

/-- The lists `S` and `S'` have the same conditions. -/
private def sameSet (S S' : List ℕ) : Bool :=
  S'.all (fun p => decide (p ∈ S)) && S.all fun p => decide (p ∈ S')

/-- The preconditions of `o` hold in `S`. -/
private def applicable (o : Operator) (S : List ℕ) : Bool :=
  o.1.all (fun p => decide (p ∈ S)) && o.2.1.all fun p => !decide (p ∈ S)

/-- `S'` has the conditions of `Result(S, (o))`. -/
private def resultOk (o : Operator) (S S' : List ℕ) : Bool :=
  if applicable o S then
    S'.all (fun f => (decide (f ∈ S) || decide (f ∈ o.2.2.1)) && !decide (f ∈ o.2.2.2)) &&
      S.all (fun f => decide (f ∈ o.2.2.2) || decide (f ∈ S')) &&
      o.2.2.1.all fun f => decide (f ∈ o.2.2.2) || decide (f ∈ S')
  else sameSet S S'

/-- The step of the frame `c` takes its state to `S'`. -/
private def stepOk (ops : List Operator) (c : Frame) (S' : List ℕ) : Bool :=
  if c.2.1 then decide (c.2.2 < ops.length) && resultOk (ops.getD c.2.2 default) c.1 S'
  else sameSet c.1 S'

/-- `S` is a goal state for the goals `G`. -/
private def goalOk (G : List ℕ × List ℕ) (S : List ℕ) : Bool :=
  G.1.all (fun p => decide (p ∈ S)) && G.2.all fun p => !decide (p ∈ S)

/-- From the frame `c` on, each step takes its state to the next state, and the last state is a
goal state. -/
private def chainFrom (ops : List Operator) (G : List ℕ × List ℕ) : Frame → Certificate → Bool
  | c, [] => goalOk G c.1
  | c, d :: T => stepOk ops c d.1 && chainFrom ops G d T

/-- A nonempty chain of states that ends in a goal state. -/
private def chainOk (ops : List Operator) (G : List ℕ × List ℕ) : Certificate → Bool
  | [] => false
  | c :: T => chainFrom ops G c T

/-- The check of a certificate against a decoded instance. -/
private def check (i : BoundedStripsPlanningInstance) (T : Certificate) : Bool :=
  wfOk i && decide (T.tail.length = i.2.2.2.2.length) && sameSet (T.headD default).1 i.2.2.1 &&
    chainOk i.2.1 i.2.2.2.1 T

private theorem satOk_iff {N : ℕ} {pos neg : List ℕ} :
    satOk N pos neg = true ↔ SatisfiableConj N pos neg := by
  simp only [satOk, SatisfiableConj, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]

private theorem wfOk_iff {i : BoundedStripsPlanningInstance} : wfOk i = true ↔ WellFormed i := by
  obtain ⟨N, ops, I, G, k⟩ := i
  simp only [wfOk, WellFormed, opOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    satOk_iff, id, and_assoc]

private theorem sameSet_iff {S S' : List ℕ} : sameSet S S' = true ↔ S.toFinset = S'.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    List.mem_toFinset]
  exact ⟨fun h p => ⟨h.2 p, h.1 p⟩, fun h => ⟨fun p => (h p).2, fun p => (h p).1⟩⟩

private theorem applicable_iff {o : Operator} {S : List ℕ} :
    applicable o S = true ↔ o.1.toFinset ⊆ S.toFinset ∧ Disjoint o.2.1.toFinset S.toFinset := by
  simp only [applicable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Finset.subset_iff, Finset.disjoint_left, List.mem_toFinset]

private theorem goalOk_iff {G : List ℕ × List ℕ} {S : List ℕ} :
    goalOk G S = true ↔ IsGoalState G S.toFinset := by
  simp only [goalOk, IsGoalState, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Finset.subset_iff, Finset.disjoint_left,
    List.mem_toFinset]

private theorem resultOk_iff {o : Operator} {S S' : List ℕ} :
    resultOk o S S' = true ↔ S'.toFinset = result S.toFinset o := by
  unfold resultOk result
  by_cases ha : applicable o S = true
  · have hc := applicable_iff.mp ha
    simp only [ha, hc, and_self, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Finset.ext_iff,
      List.mem_toFinset, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩ f
      refine ⟨h₁ f, ?_⟩
      rintro ⟨hf | hf, hd⟩
      · exact (h₂ f hf).resolve_left hd
      · exact (h₃ f hf).resolve_left hd
    · intro h
      refine ⟨⟨fun f hf => (h f).1 hf, fun f hf => ?_⟩, fun f hf => ?_⟩
      · by_cases hd : f ∈ o.2.2.2
        · exact Or.inl hd
        · exact Or.inr ((h f).2 ⟨Or.inl hf, hd⟩)
      · by_cases hd : f ∈ o.2.2.2
        · exact Or.inl hd
        · exact Or.inr ((h f).2 ⟨Or.inr hf, hd⟩)
  · have hc := mt applicable_iff.mpr ha
    simp only [ha, hc, Bool.false_eq_true, ↓reduceIte]
    exact sameSet_iff.trans eq_comm

/-- **Soundness.** A chain that passes gives a run of at most as many operators as it has steps
that ends in a goal state. -/
private theorem chainFrom_sound {ops : List Operator} {G : List ℕ × List ℕ} :
    ∀ (T : Certificate) (c : Frame), chainFrom ops G c T = true →
      ∃ plan : List (Fin ops.length), plan.length ≤ T.length ∧
        IsGoalState G (resultSeq c.1.toFinset (plan.map fun a => ops[a]))
  | [], c, h => ⟨[], le_rfl, by simpa [chainFrom, goalOk_iff, resultSeq] using h⟩
  | d :: T, c, h => by
    simp only [chainFrom, Bool.and_eq_true] at h
    obtain ⟨hs, hT⟩ := h
    obtain ⟨plan, hlen, hgoal⟩ := chainFrom_sound T d hT
    unfold stepOk at hs
    split at hs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hj, hr⟩ := hs
      refine ⟨⟨c.2.2, hj⟩ :: plan, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.getD_eq_getElem _ _ hj] at hr
      have he := resultOk_iff.mp hr
      simp only [List.map_cons, resultSeq, List.foldl_cons, Fin.getElem_fin] at hgoal ⊢
      rw [← he]
      exact hgoal
    · refine ⟨plan, by simp only [List.length_cons]; omega, ?_⟩
      rw [sameSet_iff.mp hs]
      exact hgoal

private theorem check_sound {i : BoundedStripsPlanningInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ BoundedStripsPlanningFeasible i := by
  obtain ⟨N, ops, I, G, k⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hwf, hlen⟩, hS⟩, hc⟩ := h
  refine ⟨wfOk_iff.mp hwf, ?_⟩
  cases T with
  | nil => simp [chainOk] at hc
  | cons c T =>
    obtain ⟨plan, hpl, hg⟩ := chainFrom_sound T c hc
    simp only [List.tail_cons, List.headD_cons] at hlen hS
    refine ⟨plan, by dsimp only; omega, ?_⟩
    rw [← sameSet_iff.mp hS]
    exact hg

/-! ### The certificate of a solution -/

/-- The state after a step. -/
private def next (ops : List Operator) (S : Finset ℕ) (s : Step) : Finset ℕ :=
  if s.1 then result S (ops.getD s.2 default) else S

/-- The certificate of a run: each state with the step taken from it, the last one with a step that
does nothing. -/
private noncomputable def chainOf (ops : List Operator) : Finset ℕ → List Step → Certificate
  | S, [] => [(S.toList, (false, 0))]
  | S, s :: ss => (S.toList, s) :: chainOf ops (next ops S s) ss

/-- A solution padded to `k` steps with steps that do nothing. -/
private def stepsOf {n : ℕ} (plan : List (Fin n)) (k : ℕ) : List Step :=
  plan.map (fun a => (true, a.val)) ++ List.replicate (k - plan.length) (false, 0)

private theorem chainOf_eq_cons (ops : List Operator) (S : Finset ℕ) (ss : List Step) :
    chainOf ops S ss = (S.toList, ss.headD (false, 0)) :: (chainOf ops S ss).tail := by
  cases ss <;> rfl

private theorem length_chainOf (ops : List Operator) :
    ∀ (ss : List Step) (S : Finset ℕ), (chainOf ops S ss).length = ss.length + 1
  | [], _ => rfl
  | _ :: ss, S => by simp [chainOf, length_chainOf ops ss]

private theorem chainOf_ok {ops : List Operator} {G : List ℕ × List ℕ} :
    ∀ (ss : List Step) (S : Finset ℕ), (∀ s ∈ ss, s.1 = true → s.2 < ops.length) →
      IsGoalState G (ss.foldl (next ops) S) → chainOk ops G (chainOf ops S ss) = true
  | [], S, _, hg => by simpa [chainOf, chainOk, chainFrom, goalOk_iff] using hg
  | s :: ss, S, hs, hg => by
    have ih := chainOf_ok ss (next ops S s) (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hg
    rw [chainOf_eq_cons] at ih
    simp only [chainOf, chainOk] at ih ⊢
    rw [chainOf_eq_cons]
    simp only [chainFrom, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    obtain ⟨b, j⟩ := s
    cases b with
    | true =>
      simp only [stepOk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hs _ List.mem_cons_self rfl, resultOk_iff.mpr (by simp [next])⟩
    | false =>
      simp only [stepOk, Bool.false_eq_true, ↓reduceIte]
      rw [sameSet_iff]
      simp [next]

private theorem foldl_next_stepsOf {ops : List Operator} (plan : List (Fin ops.length)) (k : ℕ)
    (S : Finset ℕ) :
    (stepsOf plan k).foldl (next ops) S = resultSeq S (plan.map fun a => ops[a]) := by
  have hr : ∀ (m : ℕ) (S : Finset ℕ),
      (List.replicate m ((false, 0) : Step)).foldl (next ops) S = S := by
    intro m
    induction m with
    | zero => intro S; rfl
    | succ m ih => intro S; simp [List.replicate_succ, next, ih]
  simp only [stepsOf, List.foldl_append, hr, resultSeq, List.foldl_map]
  congr 1
  funext S a
  simp [next]

private theorem check_complete {i : BoundedStripsPlanningInstance} (hw : WellFormed i)
    {plan : List (Fin i.2.1.length)} (hlen : plan.length ≤ i.2.2.2.2.length)
    (hg : IsGoalState i.2.2.2.1 (resultSeq i.2.2.1.toFinset (plan.map fun a => i.2.1[a]))) :
    check i (chainOf i.2.1 i.2.2.1.toFinset (stepsOf plan i.2.2.2.2.length)) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨wfOk_iff.mpr hw, ?_⟩, ?_⟩, ?_⟩
  · rw [List.length_tail, length_chainOf]
    simp [stepsOf]
    omega
  · rw [chainOf_eq_cons, List.headD_cons, sameSet_iff]
    simp
  · refine chainOf_ok _ _ (fun s hs hb => ?_) (by rwa [foldl_next_stepsOf])
    simp only [stepsOf, List.mem_append, List.mem_map, List.mem_replicate] at hs
    rcases hs with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact a.isLt
    · simp at hb

/-! ### The check on raw bit strings -/

/-- The condition `p` belongs to the list `S`, read on `delimit S ++ p`. -/
private def memRaw (S p : List Bool) : Bool :=
  anyF (fun p q => decide (decodeNat q = decodeNat p)) p S

/-- The condition `p` lies outside the list `S`, read on `delimit S ++ p`. -/
private def notMemRaw (S p : List Bool) : Bool := !memRaw S p

/-- The condition `p` lies below `N`, read on `delimit N ++ p`. -/
private def ltRaw (N p : List Bool) : Bool := decide (decodeNat p < decodeNat N)

/-- `pos` and `neg` form a satisfiable conjunction over `{0, …, N - 1}`. -/
private def satRaw (N pos neg : List Bool) : Bool :=
  allF ltRaw N pos && allF ltRaw N neg && allF notMemRaw neg pos

/-- An operator `o`, read on `delimit N ++ o`. -/
private def opOkRaw (N o : List Bool) : Bool :=
  satRaw N (firstFrame o) (firstFrame (afterFrame o)) &&
    satRaw N (firstFrame (afterFrame (afterFrame o))) (afterFrame (afterFrame (afterFrame o)))

/-- A bit `b` of the bound that is `true`. -/
private def trueRaw (_ b : List Bool) : Bool := b.headD false

/-- The well-formedness check on a raw instance `x`. -/
private def wfRaw (x : List Bool) : Bool :=
  allF opOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF ltRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    satRaw (firstFrame x) (firstFrame (firstFrame (afterFrame (afterFrame (afterFrame x)))))
      (afterFrame (firstFrame (afterFrame (afterFrame (afterFrame x))))) &&
    allF trueRaw [] (afterFrame (afterFrame (afterFrame (afterFrame x))))

/-- The lists `S` and `S'` have the same conditions. -/
private def sameSetRaw (S S' : List Bool) : Bool := allF memRaw S S' && allF memRaw S' S

/-- The preconditions of the operator `o` hold in `S`. -/
private def applicableRaw (o S : List Bool) : Bool :=
  allF memRaw S (firstFrame o) && allF notMemRaw S (firstFrame (afterFrame o))

/-- A condition `f` of `Result(S, (o))` for an applicable `o`, read on
`delimit (delimit S ++ delimit o⁺ ++ o⁻) ++ f`. -/
private def inResultRaw (c f : List Bool) : Bool :=
  (memRaw (firstFrame c) f || memRaw (firstFrame (afterFrame c)) f) &&
    notMemRaw (afterFrame (afterFrame c)) f

/-- A condition `f` in `o⁻` or in `S'`, read on `delimit (delimit o⁻ ++ S') ++ f`. -/
private def keptRaw (c f : List Bool) : Bool := memRaw (firstFrame c) f || memRaw (afterFrame c) f

/-- `S'` has the conditions of `Result(S, (o))` for the operator `o`. -/
private def resultRaw (o S S' : List Bool) : Bool :=
  if applicableRaw o S then
    allF inResultRaw (delimit S ++ afterFrame (afterFrame o)) S' &&
      allF keptRaw (delimit (afterFrame (afterFrame (afterFrame o))) ++ S') S &&
      allF keptRaw (delimit (afterFrame (afterFrame (afterFrame o))) ++ S')
        (firstFrame (afterFrame (afterFrame o)))
  else sameSetRaw S S'

/-- The step of the frame `x` takes its state to `S'`, for the operators `ops`. -/
private def stepRaw (ops x S' : List Bool) : Bool :=
  if (firstFrame (afterFrame x)).headD false then
    frameLt (afterFrame (afterFrame x)) ops &&
      resultRaw (frameAt (afterFrame (afterFrame x)) ops) (firstFrame x) S'
  else sameSetRaw (firstFrame x) S'

/-- The state `S` is a goal state for the goals `G`. -/
private def goalRaw (G S : List Bool) : Bool :=
  allF memRaw S (firstFrame G) && allF notMemRaw S (afterFrame G)

/-- A frame `x` and the next frame `y` of the chain, read on
`delimit (delimit ops ++ G) ++ delimit x ++ y`; an empty `y` marks the last state. -/
private def linkRaw (c x y : List Bool) : Bool :=
  if y.isEmpty then goalRaw (afterFrame c) (firstFrame x)
  else stepRaw (firstFrame c) x (firstFrame y)

/-- Any two frames: `all2` with it compares the numbers of frames. -/
private def countRaw (_ _ _ : List Bool) : Bool := true

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  wfRaw x &&
    all2 countRaw [] (afterFrame w) (afterFrame (afterFrame (afterFrame (afterFrame x)))) &&
    sameSetRaw (firstFrame (firstFrame w)) (firstFrame (afterFrame (afterFrame x))) &&
    all2 linkRaw
      (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame (afterFrame (afterFrame x))))
      w (afterFrame w ++ delimit [])

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BoundedStripsPlanningInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Other NP-membership proofs carry the same private decoding glue (`decodeNat_eq_of_decode`,
-- `blocks_of_decode`, `decode_frames` and `size_decodeNat_le` below); each piece can become one
-- shared lemma.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_frames {α : Type} [BitstringEncoding α] {bs : List (List Bool)}
    {as : List α} (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as) :
    bitDecode (α := List α) (bs.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem memRaw_eq {S : List Bool} {L : List ℕ} (hS : bitDecode S = some L)
    (p : List Bool) : memRaw S p = decide (decodeNat p ∈ L) := by
  rw [memRaw, anyF_decode hS (Q := fun q => decide (q = decodeNat p)) fun b a hb => by
    rw [decodeNat_eq_of_decode hb], Bool.eq_iff_iff]
  simp

private theorem allF_mem_eq {S xs : List Bool} {L M : List ℕ} (hS : bitDecode S = some L)
    (hx : bitDecode xs = some M) : allF memRaw S xs = M.all fun p => decide (p ∈ L) :=
  allF_decode hx fun b a hb => by rw [memRaw_eq hS, decodeNat_eq_of_decode hb]

private theorem allF_notMem_eq {S xs : List Bool} {L M : List ℕ} (hS : bitDecode S = some L)
    (hx : bitDecode xs = some M) : allF notMemRaw S xs = M.all fun p => !decide (p ∈ L) :=
  allF_decode hx fun b a hb => by rw [notMemRaw, memRaw_eq hS, decodeNat_eq_of_decode hb]

private theorem allF_lt_eq (N : List Bool) {xs : List Bool} {M : List ℕ}
    (hx : bitDecode xs = some M) : allF ltRaw N xs = M.all fun p => decide (p < decodeNat N) :=
  allF_decode hx fun b a hb => by rw [ltRaw, decodeNat_eq_of_decode hb]

private theorem satRaw_eq (N : List Bool) {pos neg : List Bool} {P Q : List ℕ}
    (hp : bitDecode pos = some P) (hn : bitDecode neg = some Q) :
    satRaw N pos neg = satOk (decodeNat N) P Q := by
  rw [satRaw, satOk, allF_lt_eq N hp, allF_lt_eq N hn, allF_notMem_eq hn hp]

private theorem opOkRaw_eq (N : List Bool) {o : List Bool} {op : Operator}
    (ho : bitDecode o = some op) : opOkRaw N o = opOk (decodeNat N) op := by
  obtain ⟨a, b, c, d⟩ := op
  obtain ⟨ha, ho₁⟩ := decode_pair_fields ho
  obtain ⟨hb, ho₂⟩ := decode_pair_fields ho₁
  obtain ⟨hc, hd⟩ := decode_pair_fields ho₂
  rw [opOkRaw, opOk, satRaw_eq N ha hb, satRaw_eq N hc hd]

private theorem wfRaw_eq {x : List Bool} {i : BoundedStripsPlanningInstance}
    (hx : bitDecode x = some i) : wfRaw x = wfOk i := by
  obtain ⟨N, ops, I, ⟨Gp, Gn⟩, k⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hops, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hI, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hG, hk⟩ := decode_pair_fields hx₃
  obtain ⟨hGp, hGn⟩ := decode_pair_fields hG
  rw [wfRaw, wfOk, allF_decode hops (fun o op ho => opOkRaw_eq _ ho), allF_lt_eq _ hI,
    satRaw_eq _ hGp hGn, allF_decode hk (Q := id) (fun b a hb => by
      rw [trueRaw, bool_eq_of_decode hb]; rfl), decodeNat_eq_of_decode hN]

private theorem sameSetRaw_eq {S S' : List Bool} {L L' : List ℕ} (hS : bitDecode S = some L)
    (hS' : bitDecode S' = some L') : sameSetRaw S S' = sameSet L L' := by
  rw [sameSetRaw, sameSet, allF_mem_eq hS hS', allF_mem_eq hS' hS]

private theorem resultRaw_eq {o S S' : List Bool} {op : Operator} {L L' : List ℕ}
    (ho : bitDecode o = some op) (hS : bitDecode S = some L) (hS' : bitDecode S' = some L') :
    resultRaw o S S' = resultOk op L L' := by
  obtain ⟨a, b, c, d⟩ := op
  obtain ⟨ha, ho₁⟩ := decode_pair_fields ho
  obtain ⟨hb, ho₂⟩ := decode_pair_fields ho₁
  obtain ⟨hc, hd⟩ := decode_pair_fields ho₂
  have happ : applicableRaw o S = applicable (a, b, c, d) L := by
    rw [applicableRaw, applicable, allF_mem_eq hS ha, allF_notMem_eq hS hb]
  rw [resultRaw, resultOk, happ, sameSetRaw_eq hS hS',
    allF_decode hS' (Q := fun f => (decide (f ∈ L) || decide (f ∈ c)) && !decide (f ∈ d))
      (fun f v hf => by
      rw [inResultRaw, notMemRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq hS,
        memRaw_eq hc, memRaw_eq hd, decodeNat_eq_of_decode hf]),
    allF_decode hS (Q := fun f => decide (f ∈ d) || decide (f ∈ L')) (fun f v hf => by
      rw [keptRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq hd, memRaw_eq hS',
        decodeNat_eq_of_decode hf]),
    allF_decode hc (Q := fun f => decide (f ∈ d) || decide (f ∈ L')) (fun f v hf => by
      rw [keptRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq hd, memRaw_eq hS',
        decodeNat_eq_of_decode hf])]

private theorem stepRaw_eq {ops x S' : List Bool} {os : List Operator} {c : Frame}
    {L' : List ℕ} (hops : bitDecode ops = some os) (hx : bitDecode x = some c)
    (hS' : bitDecode S' = some L') : stepRaw ops x S' = stepOk os c L' := by
  obtain ⟨L, b, j⟩ := c
  obtain ⟨hL, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hb, hj⟩ := decode_pair_fields hx₁
  have ej := decodeNat_eq_of_decode hj
  subst ej
  rw [stepRaw, stepOk, bool_eq_of_decode hb, List.headD_cons]
  cases b with
  | false => exact sameSetRaw_eq hL hS'
  | true =>
    simp only [↓reduceIte]
    rw [frameLt_decode hops]
    by_cases hlt : decodeNat (afterFrame (afterFrame x)) < os.length
    · rw [List.getD_eq_getElem _ _ hlt, resultRaw_eq (frameAt_decode hops hlt) hL hS']
    · simp [hlt]

private theorem goalRaw_eq {G S : List Bool} {g : List ℕ × List ℕ} {L : List ℕ}
    (hG : bitDecode G = some g) (hS : bitDecode S = some L) : goalRaw G S = goalOk g L := by
  obtain ⟨gp, gn⟩ := g
  obtain ⟨hp, hn⟩ := decode_pair_fields hG
  rw [goalRaw, goalOk, allF_mem_eq hS hp, allF_notMem_eq hS hn]

private theorem ne_nil_of_decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {y : List Bool} {a : α} {b : β} (h : bitDecode y = some (a, b)) : y ≠ [] := by
  obtain ⟨p, r, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  cases p <;> simp [delimit]

/-- The lockstep loop over the chain and its tail reads the chain check. -/
private theorem zip_link_eq {c : List Bool} {os : List Operator} {g : List ℕ × List ℕ}
    (hops : bitDecode (firstFrame c) = some os) (hG : bitDecode (afterFrame c) = some g) :
    ∀ (bs : List (List Bool)) (T : Certificate) (b : List Bool) (f : Frame),
      bitDecode b = some f → List.Forall₂ (fun b a => bitDecode (α := Frame) b = some a) bs T →
        ((b :: bs).zip (bs ++ [[]])).all (fun p => linkRaw c p.1 p.2) = chainFrom os g f T
  | [], [], b, f, hb, .nil => by
    obtain ⟨hL, -⟩ := decode_pair_fields hb
    simp [linkRaw, chainFrom, goalRaw_eq hG hL]
  | b' :: bs, d :: T, b, f, hb, .cons hb' hf => by
    obtain ⟨hL', -⟩ := decode_pair_fields hb'
    have ih := zip_link_eq hops hG bs T b' d hb' hf
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, chainFrom] at ih ⊢
    have hne : b'.isEmpty = false := by simpa using ne_nil_of_decode_pair hb'
    rw [ih, linkRaw, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stepRaw_eq hops hb hL']

private theorem checkRaw_eq {x w : List Bool} {i : BoundedStripsPlanningInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨N, ops, I, G, k⟩ := i
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hops, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hI, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hG, hk⟩ := decode_pair_fields hx₃
  obtain ⟨bs, hbs, hf⟩ := blocks_of_decode hw
  have ew := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  rw [checkRaw, check, wfRaw_eq hx]
  cases hf with
  | nil =>
    subst ew
    have hl : all2 linkRaw (delimit (firstFrame (afterFrame x)) ++
        firstFrame (afterFrame (afterFrame (afterFrame x)))) [] (delimit []) = false := rfl
    simp [hl, chainOk]
  | @cons b f bs' T' hb hf' =>
    have hw' : afterFrame w = (bs'.map delimit).flatten := by
      rw [ew, List.map_cons, List.flatten_cons, afterFrame_delimit]
    have hw₁ : firstFrame w = b := by rw [ew, List.map_cons, List.flatten_cons, firstFrame_delimit]
    have hT' := decode_frames hf'
    rw [← hw'] at hT'
    obtain ⟨hL, -⟩ := decode_pair_fields hb
    have hy : afterFrame w ++ delimit [] = ((bs' ++ [[]]).map delimit).flatten := by
      rw [hw', List.map_append, List.flatten_append]
      rfl
    rw [all2_decode hT' hk (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl), hw₁,
      sameSetRaw_eq hL hI, hy, ew, all2_frames]
    have hc : bitDecode (firstFrame (delimit (firstFrame (afterFrame x)) ++
        firstFrame (afterFrame (afterFrame (afterFrame x))))) = some ops := by
      rw [firstFrame_delimit]; exact hops
    have hc' : bitDecode (afterFrame (delimit (firstFrame (afterFrame x)) ++
        firstFrame (afterFrame (afterFrame (afterFrame x))))) = some G := by
      rw [afterFrame_delimit]; exact hG
    rw [zip_link_eq hc hc' bs' T' b f hb hf']
    have hall : ((T'.zip k).all fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
    have hcount : decide ((b :: bs').length = (bs' ++ [[]]).length) = true := by simp
    rw [hcount, hall, Bool.true_and, Bool.and_true]
    rfl

private theorem verify_of_decode {x w : List Bool} {i : BoundedStripsPlanningInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := BoundedStripsPlanningInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyMem {S p : List Bool → List Bool} (hS : IsPolyTime S) (hp : IsPolyTime p) :
    IsPolyTime fun s => memRaw (S s) (p s) :=
  polyAnyF (P := fun p q => decide (decodeNat q = decodeNat p))
    (polyNatEq polyAfterFrame polyFirstFrame) hp hS

private theorem polyMemFA : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
  polyMem polyFirstFrame polyAfterFrame

private theorem polyNotMemFA : IsPolyTime fun s => notMemRaw (firstFrame s) (afterFrame s) :=
  polyNotB polyMemFA

private theorem polyLtFA : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) :=
  polyNatLt polyAfterFrame polyFirstFrame

private theorem polySat {N pos neg : List Bool → List Bool} (hN : IsPolyTime N)
    (hpos : IsPolyTime pos) (hneg : IsPolyTime neg) :
    IsPolyTime fun s => satRaw (N s) (pos s) (neg s) :=
  combine Bool.and (combine Bool.and (polyAllF polyLtFA hN hpos) (polyAllF polyLtFA hN hneg))
    (polyAllF polyNotMemFA hneg hpos)

private theorem polyWf {X : List Bool → List Bool} (hX : IsPolyTime X) :
    IsPolyTime fun s => wfRaw (X s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hOp : IsPolyTime fun s => opOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polySat hF (hA.comp hF) ((hA.comp hA).comp hF))
      (polySat hF (((hA.comp hA).comp hA).comp hF) (((hA.comp hA).comp hA).comp hA))
  have hTrue : IsPolyTime fun s => trueRaw (firstFrame s) (afterFrame s) := polyHead hA
  have hN := hX.comp hF
  have hG := (((hX.comp hA).comp hA).comp hA).comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hOp hN ((hX.comp hA).comp hF))
    (polyAllF polyLtFA hN (((hX.comp hA).comp hA).comp hF)))
    (polySat hN (hG.comp hF) (hG.comp hA)))
    (polyAllF hTrue (polyConst []) ((((hX.comp hA).comp hA).comp hA).comp hA))

private theorem polySameSet {S S' : List Bool → List Bool} (hS : IsPolyTime S)
    (hS' : IsPolyTime S') : IsPolyTime fun s => sameSetRaw (S s) (S' s) :=
  combine Bool.and (polyAllF polyMemFA hS hS') (polyAllF polyMemFA hS' hS)

private theorem polyResult {o S S' : List Bool → List Bool} (ho : IsPolyTime o)
    (hS : IsPolyTime S) (hS' : IsPolyTime S') :
    IsPolyTime fun s => resultRaw (o s) (S s) (S' s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hIn : IsPolyTime fun s => inResultRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyMem (hF.comp hF) hA) (polyMem ((hF.comp hA).comp hF) hA))
      (polyNotB (polyMem ((hF.comp hA).comp hA) hA))
  have hKept : IsPolyTime fun s => keptRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyMem (hF.comp hF) hA) (polyMem (hF.comp hA) hA)
  have hD := ((ho.comp hA).comp hA).comp hA
  have hApp : IsPolyTime fun s => applicableRaw (o s) (S s) :=
    combine Bool.and (polyAllF polyMemFA hS (ho.comp hF))
      (polyAllF polyNotMemFA hS ((ho.comp hA).comp hF))
  exact polyIteB hApp (combine Bool.and (combine Bool.and
    (polyAllF hIn (polyPack hS ((ho.comp hA).comp hA)) hS')
    (polyAllF hKept (polyPack hD hS') hS))
    (polyAllF hKept (polyPack hD hS') (((ho.comp hA).comp hA).comp hF)))
    (polySameSet hS hS')

private theorem polyStep {ops x S' : List Bool → List Bool} (hops : IsPolyTime ops)
    (hx : IsPolyTime x) (hS' : IsPolyTime S') :
    IsPolyTime fun s => stepRaw (ops s) (x s) (S' s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hj := (hx.comp hA).comp hA
  exact polyIteB (polyHead ((hx.comp hA).comp hF))
    (combine Bool.and (polyFrameLt hj hops)
      (polyResult (polyFrameAt hj hops) (hx.comp hF) hS'))
    (polySameSet (hx.comp hF) hS')

private theorem polyGoal {G S : List Bool → List Bool} (hG : IsPolyTime G)
    (hS : IsPolyTime S) : IsPolyTime fun s => goalRaw (G s) (S s) :=
  combine Bool.and (polyAllF polyMemFA hS (hG.comp polyFirstFrame))
    (polyAllF polyNotMemFA hS (hG.comp polyAfterFrame))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLink : IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB ((hA.comp hA).comp polyIsEmpty) (polyGoal (hF.comp hA) ((hA.comp hF).comp hF))
      (polyStep (hF.comp hF) (hA.comp hF) ((hA.comp hA).comp hF))
  have hCount : IsPolyTime fun s => countRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyHead (polyConst [true])
  have hops := (hX.comp hA).comp hF
  have hI := ((hX.comp hA).comp hA).comp hF
  have hG := (((hX.comp hA).comp hA).comp hA).comp hF
  have hk := (((hX.comp hA).comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyWf hX)
    (polyAll2 hCount (polyConst []) (hW.comp hA) hk))
    (polySameSet ((hW.comp hF).comp hF) hI))
    (polyAll2 hLink (polyPack hops hG) hW
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hW.comp hA)
        (polyConst (delimit []))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hln : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable BoundedStripsPlanningInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hln (polyDecodable_prod hln
        (polyDecodable_prod hln hln))))
      (polyDecodable_prod hln (polyDecodable_prod (polyDecodable_prod hln hln)
        (polyDecodable_list polyDecodable_bool))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod hln (polyDecodable_prod polyDecodable_bool
      polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem result_subset (S : Finset ℕ) (o : Operator) :
    result S o ⊆ S ∪ o.2.2.1.toFinset := by
  unfold result
  split
  · exact Finset.sdiff_subset.trans le_rfl
  · exact Finset.subset_union_left

private theorem next_subset {ops : List Operator} {U : Finset ℕ}
    (hU : ∀ o ∈ ops, o.2.2.1.toFinset ⊆ U) {S : Finset ℕ} (hS : S ⊆ U) (s : Step) :
    next ops S s ⊆ U := by
  unfold next
  split
  · refine (result_subset _ _).trans (Finset.union_subset hS ?_)
    by_cases hj : s.2 < ops.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact hU _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]
      change ([] : List ℕ).toFinset ⊆ U
      simp
  · exact hS

private theorem length_encode_frame (L : List ℕ) (s : Step) :
    (bitEncode ((L, s) : Frame)).length = 2 * (bitEncode L).length + s.2.size + 4 := by
  change (delimit (bitEncode L) ++ (delimit [s.1] ++ bitEncode s.2)).length = _
  simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_encode_cons (c : Frame) (T : Certificate) :
    (bitEncode (c :: T)).length = 2 * (bitEncode c).length + 1 + (bitEncode T).length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, List.length_append, length_delimit]

private theorem length_encode_chainOf_le {ops : List Operator} {U : Finset ℕ}
    (hU : ∀ o ∈ ops, o.2.2.1.toFinset ⊆ U) (B J : ℕ)
    (hB : ∀ S ⊆ U, (bitEncode S.toList).length ≤ B) :
    ∀ (ss : List Step) (S : Finset ℕ), S ⊆ U → (∀ s ∈ ss, s.2 ≤ J) →
      (bitEncode (chainOf ops S ss)).length ≤ (ss.length + 1) * (4 * B + 2 * J.size + 9)
  | [], S, hS, _ => by
    have h := hB S hS
    rw [chainOf, length_encode_cons, length_encode_frame]
    change 2 * (2 * (bitEncode S.toList).length + (0 : ℕ).size + 4) + 1 + 0 ≤ _
    simp only [Nat.size_zero, List.length_nil]
    omega
  | s :: ss, S, hS, hs => by
    have h := hB S hS
    have hj := Nat.size_le_size (hs s List.mem_cons_self)
    have ih := length_encode_chainOf_le hU B J hB ss (next ops S s) (next_subset hU hS s)
      fun t ht => hs t (List.mem_cons_of_mem _ ht)
    rw [chainOf, length_encode_cons, length_encode_frame]
    simp only [List.length_cons]
    nlinarith

-- Other NP-membership proofs carry the same private size bound for decoded naturals.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** The certificate of a solution of at most `k` operators of a
well-formed instance is at most `9 (|x| + 1)³` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : BoundedStripsPlanningInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {plan : List (Fin i.2.1.length)} (hlen : plan.length ≤ i.2.2.2.2.length) :
    (bitEncode (chainOf i.2.1 i.2.2.1.toFinset (stepsOf plan i.2.2.2.2.length))).length ≤
      9 * (x.length + 1) ^ 3 := by
  obtain ⟨N, ops, I, G, k⟩ := i
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Op, r₂, rfl, hOp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Ip, r₃, rfl, hIp, hr₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨Gp, kp, rfl, -, hkp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₃
  dsimp only at hlen ⊢
  obtain ⟨hops, hI, -, -⟩ := hw
  set U := I.toFinset ∪ (ops.flatMap fun o => o.2.2.1).toFinset with hUdef
  have hU : ∀ o ∈ ops, o.2.2.1.toFinset ⊆ U := fun o ho p hp => by
    simp only [hUdef, Finset.mem_union, List.mem_toFinset, List.mem_flatMap] at hp ⊢
    exact Or.inr ⟨o, ho, hp⟩
  have hUN : ∀ p ∈ U, p < N := by
    intro p hp
    simp only [hUdef, Finset.mem_union, List.mem_toFinset, List.mem_flatMap] at hp
    rcases hp with hp | ⟨o, ho, hp⟩
    · exact hI p hp
    · exact (hops o ho).2.1 p hp
  have hcard : U.card ≤ I.length + (ops.map fun o => o.2.2.1.length).sum := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) ?_)
    rw [← List.length_flatMap]
    exact List.toFinset_card_le _
  have hB : ∀ S ⊆ U, (bitEncode S.toList).length ≤ U.card * (2 * N.size + 1) := by
    intro S hS
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ N.size fun a ha =>
      Nat.size_le_size (hUN a (hS (Finset.mem_toList.mp ha))).le).trans ?_
    rw [Finset.length_toList]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card hS)
  have hss : ∀ s ∈ stepsOf plan k.length, s.2 ≤ ops.length := by
    intro s hs
    simp only [stepsOf, List.mem_append, List.mem_map, List.mem_replicate] at hs
    rcases hs with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact a.isLt.le
    · exact Nat.zero_le _
  have hmain := length_encode_chainOf_le hU _ _ hB (stepsOf plan k.length) I.toFinset
    Finset.subset_union_left hss
  have hsteps : (stepsOf plan k.length).length = k.length := by
    simp only [stepsOf, List.length_append, List.length_map, List.length_replicate]
    omega
  rw [hsteps] at hmain
  have hk : k.length ≤ kp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hkp
  have hIl : I.length ≤ Ip.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hIp
  have hol : ops.length ≤ Op.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hOp
  have hadd : (ops.map fun o => o.2.2.1.length).sum ≤ Op.length := by
    refine sum_le_of_decode (fun o : Operator => o.2.2.1.length) (fun b o hb => ?_) hOp
    obtain ⟨o₁, o₂, o₃, o₄⟩ := o
    dsimp only
    obtain ⟨-, hb₁⟩ := decode_pair_fields hb
    obtain ⟨-, hb₂⟩ := decode_pair_fields hb₁
    have h := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hb₂
    have h₁ := length_afterFrame_le b
    have h₂ := length_afterFrame_le (afterFrame b)
    omega
  have hN : N.size ≤ Np.length + 1 := by
    rw [← decodeNat_eq_of_decode hNp]
    exact size_decodeNat_le Np
  have hJ : ops.length.size ≤ ops.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have hxlen : (delimit Np ++ (delimit Op ++ (delimit Ip ++ (delimit Gp ++ kp)))).length =
      2 * Np.length + 2 * Op.length + 2 * Ip.length + 2 * Gp.length + kp.length + 4 := by
    simp only [List.length_append, length_delimit]
    omega
  rw [hxlen]
  generalize hn : 2 * Np.length + 2 * Op.length + 2 * Ip.length + 2 * Gp.length + kp.length + 4 =
    n
  have hm : U.card ≤ n := by omega
  have hc : 4 * (U.card * (2 * N.size + 1)) + 2 * ops.length.size + 9 ≤
      4 * (n * (2 * (n + 1) + 1)) + 2 * n + 9 := by
    have := Nat.mul_le_mul hm (show 2 * N.size + 1 ≤ 2 * (n + 1) + 1 by omega)
    omega
  calc _ ≤ _ := hmain
    _ ≤ (n + 1) * (4 * (n * (2 * (n + 1) + 1)) + 2 * n + 9) := Nat.mul_le_mul (by omega) hc
    _ ≤ (n + 1) * (9 * (n + 1) ^ 2) := by
      refine Nat.mul_le_mul_left _ ?_
      nlinarith [Nat.zero_le (n * n)]
    _ = 9 * (n + 1) ^ 3 := by ring

/-- **BOUNDED STRIPS PLANNING with the plan length in unary belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedStripsPlanning_mem_NP :
    boundedStripsPlanningDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BoundedStripsPlanningInstance) x with
  | none =>
    simp [boundedStripsPlanningDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [boundedStripsPlanningDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, plan, hlen, hg⟩
      refine ⟨bitEncode (chainOf i.2.1 i.2.2.1.toFinset (stepsOf plan i.2.2.2.2.length)), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw hlen
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hlen hg
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning
