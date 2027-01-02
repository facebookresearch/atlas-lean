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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# BOUNDED STRIPS PLANNING (plan length in unary) belongs to NP

A certificate lists the states `S₀, S₁, …, S_k` of a run of exactly `k` steps, where `k` is the
unary bound, each state `Sₜ` together with the step `sₜ` taken from it. A step `(true, j)` applies
the operator at position `j` of `O` and a step `(false, j)` does nothing, so that a solution of at
most `k` operators fills `k` steps; the step stored with `S_k` is not read. States are lists of
conditions, compared as sets. The check `check i T` asks that the instance is well formed, that
there are `k + 1` states, that `S₀` has the conditions of `I`, that each step takes `Sₜ` to
`Sₜ₊₁`, and that `S_k` is a goal state.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  solution of at most `k` operators (its real steps). Conversely, for a well-formed instance,
  padding such a solution with steps that do nothing gives a passing certificate.
* `polyCheck`: the check runs in polynomial time on encoded values. Zipping the certificate with
  its tail pairs each state with its successor; the goal test reads the last state separately.
* `length_certificateOf_le`: for a plan of at most `k` operators, the certificate built by padding
  the plan has at most `9 (n + 1)²` bits for an instance with `n` bits in its canonical encoding.
  Each state in this run lists only conditions from the initial state and the operators' add lists,
  without repetitions.
* `boundedStripsPlanning_mem_NP`: BOUNDED STRIPS PLANNING (plan length in unary) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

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

/-! ### The check runs in polynomial time -/

private theorem chainOk_eq (ops : List Operator) (G : List ℕ × List ℕ) (T : Certificate) :
    chainOk ops G T = (!T.isEmpty && (T.zip T.tail).all (fun p => stepOk ops p.1 p.2.1) &&
      goalOk G (T.getD T.tail.length default).1) := by
  cases T with
  | nil => rfl
  | cons c T =>
    simp only [chainOk, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.tail_cons]
    induction T generalizing c with
    | nil => rfl
    | cons d T ih =>
      simp only [chainFrom, ih d, List.zip_cons_cons, List.all_cons, List.length_cons,
        List.getD_cons_succ, Bool.and_assoc]

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail

private theorem polyCheck :
    PolyRaw (fun z : BoundedStripsPlanningInstance × Certificate => check z.1 z.2) := by
  unfold check wfOk
  delta opOk
  simp only [satOk, chainOk_eq, stepOk, resultOk, applicable, sameSet, goalOk]
  fun_prop

/-! ### Encoding length of the run constructed from a plan -/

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

private theorem length_encode_chainOf_le {ops : List Operator} {U : List ℕ}
    (hU : ∀ o ∈ ops, o.2.2.1.toFinset ⊆ U.toFinset) (ss : List Step) (S : Finset ℕ)
    (hS : S ⊆ U.toFinset) (hs : ∀ s ∈ ss, s.2 ≤ ops.length) :
    (bitEncode (chainOf ops S ss)).length ≤
      (ss.length + 1) * (4 * (bitEncode U).length + 2 * ops.length + 9) := by
  -- Each condition occurs only once in the constructed state, so its encoding can be
  -- charged to one occurrence in `U`.
  have frame (A : Finset ℕ) (ha : A ⊆ U.toFinset) (s : Step) (hj : s.2 ≤ ops.length) :
      2 * (bitEncode (A.toList, s)).length + 1 ≤ 4 * (bitEncode U).length + 2 * ops.length + 9 := by
    obtain ⟨l, hp, hl⟩ := List.subperm_of_subset A.nodup_toList
      (show A.toList ⊆ U from fun _ hx => List.mem_toFinset.mp (ha (Finset.mem_toList.mp hx)))
    have he : (bitEncode l).length = (bitEncode A.toList).length :=
      ((hp.map bitEncode).map delimit).flatten.length_eq
    have hb := length_bitEncode_sublist hl
    have hs' := (size_le_self s.2).trans hj
    simp only [length_bitEncode_prod, length_bitEncode_bool, BinaryNatEncoding.length_bitEncode]
    omega
  induction ss generalizing S with
  | nil =>
    simpa only [chainOf, length_bitEncode_cons, PolyRaw.encode_nil, List.length_nil, zero_add,
      add_zero, one_mul] using frame S hS (false, 0) (Nat.zero_le _)
  | cons s ss ih =>
    rw [chainOf, length_bitEncode_cons, List.length_cons]
    conv_rhs => rw [Nat.succ_mul, add_comm]
    exact Nat.add_le_add (frame S hS s (hs _ List.mem_cons_self))
      (ih _ (next_subset hU hS s) (fun t ht => hs t (List.mem_cons_of_mem _ ht)))

private theorem length_certificateOf_le {i : BoundedStripsPlanningInstance}
    {plan : List (Fin i.2.1.length)} (hlen : plan.length ≤ i.2.2.2.2.length) :
    (bitEncode (chainOf i.2.1 i.2.2.1.toFinset (stepsOf plan i.2.2.2.2.length))).length ≤
      9 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨N, ops, I, G, k⟩ := i
  dsimp only at hlen ⊢
  let U := I ++ ops.flatMap fun o => o.2.2.1
  have hU : ∀ o ∈ ops, o.2.2.1.toFinset ⊆ U.toFinset := fun o ho _ hp =>
    List.mem_toFinset.mpr (List.mem_append_right I (List.mem_flatMap_of_mem ho
      (List.mem_toFinset.mp hp)))
  have hI : I.toFinset ⊆ U.toFinset := fun _ hp =>
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hp))
  have hss : ∀ s ∈ stepsOf plan k.length, s.2 ≤ ops.length := by
    intro s hs
    simp only [stepsOf, List.mem_append, List.mem_map, List.mem_replicate] at hs
    rcases hs with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact a.isLt.le
    · exact Nat.zero_le _
  have hadd (os : List Operator) :
      (bitEncode (os.flatMap fun o => o.2.2.1)).length ≤ (bitEncode os).length := by
    induction os with
    | nil => exact le_rfl
    | cons o ops ih =>
      rw [List.flatMap_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons]
      have ho := (PolyRaw.length_encode_fst_le o.2.2).trans
        ((PolyRaw.length_encode_snd_le o.2).trans (PolyRaw.length_encode_snd_le o))
      omega
  refine (length_encode_chainOf_le hU _ _ hI hss).trans ?_
  have hsteps : (stepsOf plan k.length).length = k.length := by
    simp only [stepsOf, List.length_append, List.length_map, List.length_replicate]
    omega
  rw [hsteps, sq, mul_left_comm]
  have ha := hadd ops
  have hk := PolyRaw.length_le_encode_list k
  have hops := PolyRaw.length_le_encode_list ops
  simp only [U, PolyRaw.encode_append, List.length_append, length_bitEncode_prod]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **BOUNDED STRIPS PLANNING with the plan length in unary belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedStripsPlanning_mem_NP :
    boundedStripsPlanningDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_list polyCanonical_nat
  have dn := polyDecodable_list polyDecodable_nat
  have cGoal := polyCanonical_prod cn cn
  have dGoal := polyDecodable_prod dn dn
  have cOps := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cGoal))
  have dOps := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dGoal))
  have cInst : PolyCanonical BoundedStripsPlanningInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod cOps
      (polyCanonical_prod cn (polyCanonical_prod cGoal (polyCanonical_list polyCanonical_bool))))
  have dInst : PolyDecodable BoundedStripsPlanningInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod dOps
      (polyDecodable_prod dn (polyDecodable_prod dGoal (polyDecodable_list polyDecodable_bool))))
  have cCert : PolyCanonical Certificate :=
    polyCanonical_list (polyCanonical_prod cn
      (polyCanonical_prod polyCanonical_bool polyCanonical_nat))
  have dCert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  refine mem_NP_of_polyRaw cInst dInst cCert dCert
    (P := fun i => WellFormed i ∧ BoundedStripsPlanningFeasible i) ?_ polyCheck
    (fun _ _ => check_sound) (Polynomial.C 9 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := BoundedStripsPlanningInstance) x <;>
      simp [boundedStripsPlanningDec, hx]
  · rintro i ⟨hw, plan, hlen, hg⟩
    refine ⟨_, check_complete hw hlen hg, ?_⟩
    simpa using length_certificateOf_le (i := i) (plan := plan) hlen

end MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning
