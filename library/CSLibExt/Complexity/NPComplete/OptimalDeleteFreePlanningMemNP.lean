/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests

/-!
# OPTIMAL DELETE-FREE PLANNING belongs to NP

An instance `(O, I, G, K)` lists actions `O[j] = (pre, add)`, the initial atoms `I`, the goal atoms
`G` and a bound `K`; it is a yes-instance when some plan of at most `K` actions of `O` takes `I` to
a state containing `G` (`OptimalDeleteFreePlanningFeasible`).

* `exists_nodup_result_eq`: a plan can be shortened to one whose actions are pairwise distinct, so
  that it has at most `|O|` actions, without changing the state it reaches. A repeated action finds
  its add list already present, as states only grow, so leaving out every later repetition changes
  no state.
* A certificate lists the steps of a plan as pairs `(τ, a)`: a time `τ` and a position `a` in `O`.
  The check `check i E` asks for at most `K` steps, each naming an action of `O` whose preconditions
  are in `I` or added by a step of smaller time, and for each goal atom to be in `I` or added by a
  step of time below `K`. Times are only compared, and the steps need not be distinct.
* `check_sound`: a passing certificate, with its steps sorted by time, is a plan of at most `K`
  actions that reaches every goal atom. `check_complete`: a plan of at most `K` actions that
  executes from `I` and reaches all goals passes its own certificate, step `t` getting time `t`;
  for a plan of at most `|O|` actions it has at most `9 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `checkPoly`: the test looks up the action of each step and checks support by searching the
  initial atoms and the steps of the certificate.
* `optimalDeleteFreePlanning_mem_NP`: OPTIMAL DELETE-FREE PLANNING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests

/-! ### Short plans -/

private theorem applyAction_eq_some {S S' : Finset ℕ} {o : List ℕ × List ℕ} :
    applyAction S o = some S' ↔ o.1.toFinset ⊆ S ∧ S' = S ∪ o.2.toFinset := by
  unfold applyAction
  split_ifs with h
  · simp only [Option.some.injEq, h, true_and]
    exact eq_comm
  · simp [h]

private theorem result_cons_eq_some {O : List (List ℕ × List ℕ)} {S S' : Finset ℕ}
    {a : Fin O.length} {p : List (Fin O.length)} :
    result O S (a :: p) = some S' ↔
      O[a].1.toFinset ⊆ S ∧ result O (S ∪ O[a].2.toFinset) p = some S' := by
  simp only [result, Option.bind_eq_some_iff, applyAction_eq_some]
  constructor
  · rintro ⟨S₁, ⟨hpre, rfl⟩, h⟩
    exact ⟨hpre, h⟩
  · rintro ⟨hpre, h⟩
    exact ⟨_, ⟨hpre, rfl⟩, h⟩

/-- The plan `p` without the actions of `used` and without repetitions: each action is kept at its
first occurrence. -/
private def shorten {n : ℕ} (used : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | a :: p => if a ∈ used then shorten used p else a :: shorten (a :: used) p

/-- In an executable plan, leaving out actions whose add lists are already present changes no
state. -/
private theorem result_shorten {O : List (List ℕ × List ℕ)} :
    ∀ (used p : List (Fin O.length)) {S S' : Finset ℕ},
      (∀ a ∈ used, O[a].2.toFinset ⊆ S) → result O S p = some S' →
        result O S (shorten used p) = some S'
  | _, [], _, _, _, h => h
  | used, a :: p, S, S', hu, h => by
    obtain ⟨hpre, h⟩ := result_cons_eq_some.mp h
    by_cases ha : a ∈ used
    · rw [Finset.union_eq_left.mpr (hu a ha)] at h
      simpa only [shorten, ha, ite_true] using result_shorten used p hu h
    · simp only [shorten, ha, ite_false]
      refine result_cons_eq_some.mpr ⟨hpre, result_shorten (a :: used) p ?_ h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Finset.subset_union_right
      · exact (hu b hb).trans Finset.subset_union_left

private theorem notMem_shorten {n : ℕ} :
    ∀ (used p : List (Fin n)) {b : Fin n}, b ∈ shorten used p → b ∉ used
  | _, [], _, h => by simp [shorten] at h
  | used, a :: p, b, h => by
    by_cases ha : a ∈ used
    · simp only [shorten, ha, ite_true] at h
      exact notMem_shorten used p h
    · simp only [shorten, ha, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact fun hb => notMem_shorten (a :: used) p h (List.mem_cons_of_mem a hb)

private theorem nodup_shorten {n : ℕ} : ∀ (used p : List (Fin n)), (shorten used p).Nodup
  | _, [] => List.nodup_nil
  | used, a :: p => by
    by_cases ha : a ∈ used
    · simpa only [shorten, ha, ite_true] using nodup_shorten used p
    · simp only [shorten, ha, ite_false]
      exact List.Nodup.cons (fun h => notMem_shorten (a :: used) p h List.mem_cons_self)
        (nodup_shorten _ p)

private theorem length_shorten_le {n : ℕ} :
    ∀ (used p : List (Fin n)), (shorten used p).length ≤ p.length
  | _, [] => le_rfl
  | used, a :: p => by
    by_cases ha : a ∈ used
    · simp only [shorten, ha, ite_true, List.length_cons]
      exact (length_shorten_le used p).trans (Nat.le_succ _)
    · simp only [shorten, ha, ite_false, List.length_cons]
      exact Nat.succ_le_succ (length_shorten_le _ p)

/-- **Delete-free plans can be shortened to distinct actions.** Let $O = (o_0, \dots, o_{m-1})$ be
a list of actions, each a pair $o_j = (\mathrm{pre}(o_j), \mathrm{add}(o_j))$ of lists of natural
numbers, and call a finite set of natural numbers a state. Applying $o_j$ to a state $S$ gives the
state $S \cup \mathrm{add}(o_j)$ when every element of $\mathrm{pre}(o_j)$ lies in $S$, and is
undefined otherwise; a plan, a list $(j_1, \dots, j_n)$ of positions in $O$, is applied from left to
right and is undefined as soon as one of its actions is inapplicable. If a plan $p$ of length $n$
applied to a state $S$ gives the state $S'$, then some plan $q$ whose positions are pairwise
distinct, of length at most $n$ and at most $m$, applied to $S$ also gives $S'$.

Source: derived here. -/
theorem exists_nodup_result_eq {O : List (List ℕ × List ℕ)} {S S' : Finset ℕ}
    {p : List (Fin O.length)} (h : result O S p = some S') :
    ∃ q : List (Fin O.length), q.Nodup ∧ q.length ≤ p.length ∧ q.length ≤ O.length ∧
      result O S q = some S' :=
  ⟨shorten [] p, nodup_shorten [] p, length_shorten_le [] p,
    by simpa using (nodup_shorten [] p).length_le_card, result_shorten [] p (by simp) h⟩

/-! ### The check on decoded instances -/

/-- The certificate: a time `τ` and a position `a` in the action list for each step. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- The atom `f` is in `I`, or is added by the action of a step of `E` that names an action of `O`
and has a time below `τ`. -/
private def supported (O : List (List ℕ × List ℕ)) (I : List ℕ) (E : Certificate) (τ f : ℕ) :
    Bool :=
  I.any (fun g => decide (g = f)) ||
    E.any fun e => decide (e.2 < O.length) && decide (e.1 < τ) &&
      (O.getD e.2 ([], [])).2.any fun g => decide (g = f)

/-- The check of a certificate against a decoded instance: at most `K` steps, each naming an action
whose preconditions are supported at its time, and goal atoms supported at time `K`. -/
private def check (i : OptimalDeleteFreePlanningInstance) (E : Certificate) : Bool :=
  !decide (i.2.2.2 < E.length) &&
    E.all (fun e => decide (e.2 < i.1.length) &&
      (i.1.getD e.2 ([], [])).1.all (supported i.1 i.2.1 E e.1)) &&
    i.2.2.1.all (supported i.1 i.2.1 E i.2.2.2)

private theorem supported_eq_true {O : List (List ℕ × List ℕ)} {I : List ℕ} {E : Certificate}
    {τ f : ℕ} :
    supported O I E τ f = true ↔
      f ∈ I ∨ ∃ e ∈ E, e.2 < O.length ∧ e.1 < τ ∧ f ∈ (O.getD e.2 ([], [])).2 := by
  simp [supported, List.any_eq_true, and_assoc]

/-- Steps sorted by time, each with its preconditions in `S` or added by an earlier step, form a
plan from `S` that reaches a state containing every add list of its actions. -/
private theorem run {O : List (List ℕ × List ℕ)} :
    ∀ (L : Certificate) (S : Finset ℕ), L.Pairwise (fun e e' => e.1 ≤ e'.1) →
      (∀ e ∈ L, e.2 < O.length) →
      (∀ e ∈ L, ∀ f ∈ (O.getD e.2 ([], [])).1, f ∈ S ∨
        ∃ e' ∈ L, e'.1 < e.1 ∧ f ∈ (O.getD e'.2 ([], [])).2) →
      ∃ p : List (Fin O.length), p.length = L.length ∧ ∃ S', result O S p = some S' ∧
        S ⊆ S' ∧ ∀ e ∈ L, (O.getD e.2 ([], [])).2.toFinset ⊆ S'
  | [], S, _, _, _ => ⟨[], rfl, S, rfl, subset_refl _, by simp⟩
  | e :: L, S, hpw, hlt, hsup => by
    obtain ⟨hle, hpw⟩ := List.pairwise_cons.mp hpw
    have he := hlt e List.mem_cons_self
    have hget : O[(⟨e.2, he⟩ : Fin O.length)] = O.getD e.2 ([], []) :=
      (List.getD_eq_getElem _ _ he).symm
    have hpre : (O.getD e.2 ([], [])).1.toFinset ⊆ S := by
      intro f hf
      rcases hsup e List.mem_cons_self f (List.mem_toFinset.mp hf) with h | ⟨e', he', hlt', -⟩
      · exact h
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact absurd hlt' (lt_irrefl _)
        · exact absurd hlt' (not_lt.mpr (hle e' he'))
    obtain ⟨p, hp, S', hres, hsub, hadd⟩ := run L (S ∪ (O.getD e.2 ([], [])).2.toFinset) hpw
      (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
      (fun e'' he'' f hf => by
        rcases hsup e'' (List.mem_cons_of_mem _ he'') f hf with h | ⟨e', he', hlt', hf'⟩
        · exact Or.inl (Finset.mem_union_left _ h)
        · rcases List.mem_cons.mp he' with rfl | he'
          · exact Or.inl (Finset.mem_union_right _ (List.mem_toFinset.mpr hf'))
          · exact Or.inr ⟨e', he', hlt', hf'⟩)
    refine ⟨⟨e.2, he⟩ :: p, by simp [hp], S', ?_, ?_, ?_⟩
    · rw [result_cons_eq_some, hget]
      exact ⟨hpre, hres⟩
    · exact Finset.subset_union_left.trans hsub
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact Finset.subset_union_right.trans hsub
      · exact hadd e' he'

/-- **Soundness.** A passing certificate gives a plan of at most `K` actions that reaches the
goals. -/
private theorem check_sound {i : OptimalDeleteFreePlanningInstance} {E : Certificate}
    (h : check i E = true) : OptimalDeleteFreePlanningFeasible i := by
  obtain ⟨O, I, G, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hK, hE⟩, hG⟩ := h
  let L := E.mergeSort fun e e' => decide (e.1 ≤ e'.1)
  have hperm : L.Perm E := List.mergeSort_perm _ _
  have hpw : L.Pairwise fun e e' => e.1 ≤ e'.1 :=
    (List.pairwise_mergeSort (le := fun e e' : ℕ × ℕ => decide (e.1 ≤ e'.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) E).imp
      (fun h => by simpa using h)
  obtain ⟨p, hp, S', hres, hsub, hadd⟩ := run (O := O) L I.toFinset hpw
    (fun e he => (hE e (hperm.mem_iff.mp he)).1)
    (fun e he f hf => by
      rcases supported_eq_true.mp ((hE e (hperm.mem_iff.mp he)).2 f hf) with h |
        ⟨e', he', -, hlt', hf'⟩
      · exact Or.inl (List.mem_toFinset.mpr h)
      · exact Or.inr ⟨e', hperm.mem_iff.mpr he', hlt', hf'⟩)
  refine ⟨p, by rw [hp, hperm.length_eq]; exact hK, S', hres, fun g hg => ?_⟩
  rcases supported_eq_true.mp (hG g (List.mem_toFinset.mp hg)) with h | ⟨e', he', -, -, hf'⟩
  · exact hsub (List.mem_toFinset.mpr h)
  · exact hadd e' (hperm.mem_iff.mpr he') (List.mem_toFinset.mpr hf')

/-- The certificate of a plan whose first step gets time `t`, each later step the next time. -/
private def certificateOf {n : ℕ} : List (Fin n) → ℕ → Certificate
  | [], _ => []
  | a :: p, t => (t, (a : ℕ)) :: certificateOf p (t + 1)

private theorem length_certificateOf {n : ℕ} :
    ∀ (p : List (Fin n)) (t : ℕ), (certificateOf p t).length = p.length
  | [], _ => rfl
  | a :: p, t => by simp [certificateOf, length_certificateOf p (t + 1)]

private theorem mem_certificateOf {n : ℕ} :
    ∀ {p : List (Fin n)} {t : ℕ} {e : ℕ × ℕ}, e ∈ certificateOf p t →
      t ≤ e.1 ∧ e.1 < t + p.length ∧ e.2 < n
  | [], _, _, h => by simp [certificateOf] at h
  | a :: p, t, e, h => by
    simp only [certificateOf, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.length_cons, le_refl, true_and]
      exact ⟨by omega, a.isLt⟩
    · have := mem_certificateOf h
      simp only [List.length_cons]
      omega

/-- In an executable plan, each precondition is in the initial state or added by an earlier step,
and so is each atom of the final state. -/
private theorem certificateOf_spec {O : List (List ℕ × List ℕ)} :
    ∀ {p : List (Fin O.length)} {S S' : Finset ℕ} (t : ℕ), result O S p = some S' →
      (∀ e ∈ certificateOf p t, ∀ f ∈ (O.getD e.2 ([], [])).1, f ∈ S ∨
        ∃ e' ∈ certificateOf p t, e'.1 < e.1 ∧ f ∈ (O.getD e'.2 ([], [])).2) ∧
      (∀ g ∈ S', g ∈ S ∨
        ∃ e' ∈ certificateOf p t, e'.1 < t + p.length ∧ g ∈ (O.getD e'.2 ([], [])).2)
  | [], S, S', _, h => by
    have hS : S' = S := (Option.some.inj h).symm
    subst hS
    exact ⟨by simp [certificateOf], fun g hg => Or.inl hg⟩
  | a :: p, S, S', t, h => by
    obtain ⟨hpre, h⟩ := result_cons_eq_some.mp h
    have hget : O.getD (a : ℕ) ([], []) = O[a] := List.getD_eq_getElem _ _ a.isLt
    obtain ⟨ih₁, ih₂⟩ := certificateOf_spec (t + 1) h
    refine ⟨fun e he f hf => ?_, fun g hg => ?_⟩
    · simp only [certificateOf, List.mem_cons] at he
      rcases he with rfl | he
      · rw [hget] at hf
        exact Or.inl (hpre (List.mem_toFinset.mpr hf))
      · have ht := (mem_certificateOf he).1
        rcases ih₁ e he f hf with h | ⟨e', he', hlt, hf'⟩
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl h
          · refine Or.inr ⟨(t, a), List.mem_cons_self, by simp only; omega, ?_⟩
            rw [hget]
            exact List.mem_toFinset.mp h
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hlt, hf'⟩
    · rcases ih₂ g hg with h | ⟨e', he', hlt, hf'⟩
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl h
        · refine Or.inr ⟨(t, a), List.mem_cons_self, by simp, ?_⟩
          rw [hget]
          exact List.mem_toFinset.mp h
      · refine Or.inr ⟨e', List.mem_cons_of_mem _ he', ?_, hf'⟩
        simp only [List.length_cons]
        omega

/-- **Completeness.** A plan of at most `K` actions that reaches the goals passes its own
certificate. -/
private theorem check_complete {O : List (List ℕ × List ℕ)} {I G : List ℕ} {K : ℕ}
    {q : List (Fin O.length)} {S : Finset ℕ} (hres : result O I.toFinset q = some S)
    (hG : G.toFinset ⊆ S) (hK : q.length ≤ K) :
    check (O, I, G, K) (certificateOf q 0) = true := by
  obtain ⟨hpre, hgoal⟩ := certificateOf_spec 0 hres
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq, length_certificateOf]
  refine ⟨⟨hK, fun e he => ⟨(mem_certificateOf he).2.2, fun f hf => ?_⟩⟩, fun g hg => ?_⟩
  · rw [supported_eq_true]
    rcases hpre e he f hf with h | ⟨e', he', hlt, hf'⟩
    · exact Or.inl (List.mem_toFinset.mp h)
    · exact Or.inr ⟨e', he', (mem_certificateOf he').2.2, hlt, hf'⟩
  · rw [supported_eq_true]
    rcases hgoal g (hG (List.mem_toFinset.mpr hg)) with h | ⟨e', he', hlt, hf'⟩
    · exact Or.inl (List.mem_toFinset.mp h)
    · exact Or.inr ⟨e', he', (mem_certificateOf he').2.2, by omega, hf'⟩

/-! ### Polynomial-time tests on decoded inputs -/

private theorem checksSupported {α : Type} [BitstringEncoding α]
    {O : α → List (List ℕ × List ℕ)} {I : α → List ℕ} {E : α → Certificate} {τ f : α → ℕ}
    (hO : Decoded.Reads O) (hI : Decoded.Reads I) (hE : Decoded.Reads E)
    (hτ : Decoded.Reads τ) (hf : Decoded.Reads f) :
    Checks (fun x => supported (O x) (I x) (E x) (τ x) (f x) = true) := by
  simp only [supported_eq_true]
  apply Checks.or (Checks.mem hf hI)
  apply Checks.any hE
  have he := (Decoded.source (α := α × (ℕ × ℕ))).right
  apply Checks.and (he.right.ltLen hO.up)
  exact (Checks.lt he.left hτ.up).and (Checks.mem hf.up (hO.up.getD he.right ([], [])).right)

private theorem checkPoly :
    Checks (fun z : OptimalDeleteFreePlanningInstance × Certificate => check z.1 z.2 = true) := by
  have h := Decoded.source (α := OptimalDeleteFreePlanningInstance × Certificate)
  have hO := h.left.left
  have hI := h.left.right.left
  have hG := h.left.right.right.left
  have hK := h.left.right.right.right
  have hE := h.right
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq, and_assoc]
  apply Checks.and (Checks.lengthLe hE hK)
  apply Checks.and
  · apply Checks.all hE
    have he := (Decoded.source
      (α := (OptimalDeleteFreePlanningInstance × Certificate) × ℕ × ℕ)).right
    apply Checks.and (he.right.ltLen hO.up)
    apply Checks.all (hO.up.getD he.right ([], [])).left
    exact checksSupported hO.up.up hI.up.up hE.up.up he.left.up Decoded.source.right
  · apply Checks.all hG
    exact checksSupported hO.up hI.up hE.up hK.up Decoded.source.right

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a plan with at most `|O|` actions is at most
`9 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : OptimalDeleteFreePlanningInstance} (hx : bitDecode x = some i)
    {q : List (Fin i.1.length)} (hq : q.length ≤ i.1.length) :
    (bitEncode (certificateOf q 0)).length ≤ 9 * (x.length + 1) ^ 2 := by
  have hO : i.1.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le (b := i.2) hx
  have h := GraphColoring.Verification.witness_length_le (certificateOf q 0) x.length
    (fun e he => by
      have := mem_certificateOf he
      omega)
  rw [length_certificateOf] at h
  have h' : q.length * (6 * x.length + 3) ≤ x.length * (6 * x.length + 3) :=
    Nat.mul_le_mul_right _ (hq.trans hO)
  nlinarith

/-- **OPTIMAL DELETE-FREE PLANNING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem optimalDeleteFreePlanning_mem_NP :
    optimalDeleteFreePlanningDec ∈ Cslib.Complexity.NP := by
  classical
  have hlist := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable OptimalDeleteFreePlanningInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hlist hlist))
      (polyDecodable_prod hlist (polyDecodable_prod hlist polyDecodable_nat))
  have hc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_checks (good := OptimalDeleteFreePlanningFeasible)
    (check := fun i E => check i E = true) hi hc (Polynomial.C 9 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := OptimalDeleteFreePlanningInstance) x <;>
      simp [optimalDeleteFreePlanningDec, hx]
  · obtain ⟨p, hp, S, hres, hG⟩ := h
    obtain ⟨q, -, hqp, hqO, hq⟩ := exists_nodup_result_eq hres
    exact ⟨certificateOf q 0, check_complete hq hG (hqp.trans hp),
      by simpa using length_certificateOf_le_of_decode hx hqO⟩

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
