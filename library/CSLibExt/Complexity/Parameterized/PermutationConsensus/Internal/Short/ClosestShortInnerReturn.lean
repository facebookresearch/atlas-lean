/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortInnerRunner

/-! # Closest Short Inner Return -/

@[expose] public section

namespace Cslib.Complexity.ClosestShortInner

open Equiv Turing Function
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord ShortLocalMove)
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
  (SearchNode innerClassify wireNode innerContext disagreement fanout visitCap
    radiusTest RadiusRun radius_run length_searchChoices_le movesNear)

set_option autoImplicit false

variable {n : ℕ}

/- Inner-host stack and label types. -/
abbrev HostK := DepthFirst.Stack K
abbrev HostLab := DepthFirst.Label Lab
abbrev HostCfg := TM2.Cfg (fun _ : HostK => Bool) HostLab Bool

/- Call the inner host without emitting a separate answer bit. The already cleaned `.emit`
label carries the answer and is a genuine halt instruction for stack embedding. -/
noncomputable def callableHost : HostLab → TM2.Stmt (fun _ : HostK => Bool) HostLab Bool
  | .emit _ => .halt
  | l => component.host l

@[simp] lemma callableHost_return (b : Bool) : callableHost (.emit b) = .halt := rfl

private lemma iterate_none (M : HostLab → TM2.Stmt (fun _ : HostK => Bool) HostLab Bool) (k : ℕ) :
    (flip bind (TM2.step M))^[k] (none : Option HostCfg) = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma live_from_live {M : HostLab → TM2.Stmt (fun _ : HostK => Bool) HostLab Bool}
    {k : ℕ} {x y : HostCfg} (hr : Run M k x y) (hy : y.l ≠ none) : x.l ≠ none := by
  intro hx
  cases k with
  | zero =>
    have h : (some x : Option HostCfg) = some y := hr
    exact hy ((congrArg TM2.Cfg.l (Option.some.inj h)).symm.trans hx)
  | succ k =>
    obtain ⟨l, b, s⟩ := x
    change l = none at hx
    subst l
    unfold Run at hr
    rw [Function.iterate_succ_apply] at hr
    change (flip bind (TM2.step M))^[k] (none : Option HostCfg) = some y at hr
    rw [iterate_none] at hr
    contradiction

private lemma run_callable {k : ℕ} {x y : HostCfg} (h : Run component.host k x y)
    (hy : y.l ≠ none) : Run callableHost k x y := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    have hx := live_from_live h hy
    obtain ⟨l, b, s⟩ := x
    cases l with
    | none => exact (hx rfl).elim
    | some l =>
      let z := TM2.stepAux (component.host l) b s
      have hz : Run component.host k z y := by
        unfold Run at h ⊢
        rw [Function.iterate_succ_apply] at h
        exact h
      have hs : callableHost l = component.host l := by
        cases l with
        | emit ans => exact (live_from_live hz hy (by rfl)).elim
        | _ => rfl
      have h₁ : Run callableHost 1 ⟨some l, b, s⟩ z := Run.single (by rw [hs])
      exact (h₁.trans (ih hz)).of_eq (by omega)

/- The reusable labelled host performs the same search and the same final cleanup as the
standalone host, but carries the answer in its return label rather than in an output tape. -/
theorem run_typed_return (y : Perm (Fin n)) (m : List Bool) (d b : ℕ) (ms : List (ShortLocalMove n))
    (hm : m.length = n) (ho : OrderedMask m ms) (hb : ms.length ≤ b)
    {pending log : List (SearchNode n)} {ans : Bool}
    (h : DepthFirst.Typed.Visits (innerClassify ms y) pending ans log) (hg : ∀ a ∈ pending, a.1 ≤ d)
    (v : Bool) :
    let ps := pending.map (wireNode (innerContext y m))
    let T := localTime (bitEncode (permWord y)).length n d
    RunLe callableHost (component.haltTime (DepthFirst.frames ps).length
      (payloadBound y m d) (childBound y m d b) T log.length)
      (DepthFirst.ready ps v) ⟨some (.emit ans), false, fun _ => []⟩ := by
  let ps := pending.map (wireNode (innerContext y m))
  let T := localTime (bitEncode (permWord y)).length n d
  let P := payloadBound y m d
  let C := childBound y m d b
  let N := (DepthFirst.frames ps).length
  let steps := log.length * DepthFirst.visitTime P C T + 1
  let cap := N + MetaMathlibExt.TM2Composition.pushBound component.machine * steps
  obtain ⟨v', fr, S, k, hk, hr⟩ := run_typed_answer y m d b ms hm ho hb h hg v
  let after : HostK → List Bool := DepthFirst.hostStacks fr [] S
  have hc (j : HostK) : ((DepthFirst.ready ps v : HostCfg).stk j).length ≤ N := by
    cases j <;> simp [DepthFirst.ready, DepthFirst.hostStacks, N]
  have hh (j : HostK) : (after j).length ≤ cap := by
    have hlen := Host.stk_length_le component.machine hc hr j
    exact hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)
  have hn : component.cleanupStacks.Nodup := by
    have hks := component.ks_nodup.map (fun _ _ h => DepthFirst.Stack.comp.inj h)
    simp [DepthFirst.Component.cleanupStacks, hks]
  have hmem (j : HostK) : j ∈ component.cleanupStacks ↔ j ≠ .output := by
    cases j <;> simp [DepthFirst.Component.cleanupStacks, component.mem_ks]
  have hclean := clean_run (M := component.host) (ks := component.cleanupStacks)
    (self := .answer ans) (next := .emit ans) rfl hn cap v' after (fun j _ => hh j)
  have he : (fun j => if j ∈ component.cleanupStacks then [] else after j) = fun _ => [] := by
    funext j
    by_cases hj : j = .output
    · subst j; simp [hmem, after, DepthFirst.hostStacks]
    · simp [hmem, hj]
  rw [he] at hclean
  obtain ⟨q, hq, hrun⟩ := (hr.le hk).trans hclean
  refine ⟨q, ?_, run_callable hrun (by simp)⟩
  exact hq.trans (show steps + (cap + 1) ≤ steps + cap + 2 by omega)

set_option maxRecDepth 1024 in
/- Radius call after a passing cutoff, with the exact framed root from `radiusRoot` and a
clean, embeddable answer label. -/
theorem run_radius_return (x y : Perm (Fin n)) (d : ℕ) (hc : (disagreement x y).card ≤ 3 * d)
    (v : Bool) :
    let ps := [radiusRoot x y d]
    let m := ClosestShortSetup.neighborhoodWord d x y
    let T := localTime (bitEncode (permWord y)).length n d
    ∃ k, k ≤ visitCap d ∧ RunLe callableHost (component.haltTime (DepthFirst.frames ps).length
      (payloadBound y m d) (childBound y m d (fanout d)) T k)
      (DepthFirst.ready ps v) ⟨some (.emit (radiusTest d x y)), false, fun _ => []⟩ := by
  let m := ClosestShortSetup.neighborhoodWord d x y
  let ms := movesNear (3 * d) (disagreement x y)
  have hM : ms.length ≤ fanout d := by
    have h := length_searchChoices_le (show d ≤ 2 * d by omega) hc
    refine h.trans ?_
    unfold fanout
    ring_nf
    omega
  have hm : m.length = n := by simp [m, ClosestShortSetup.neighborhoodWord]
  obtain ⟨k, hvisit, hk⟩ := radius_run d x y
  generalize he : radiusTest d x y = ans at hvisit ⊢
  cases hvisit with
  | cutoff hh => exact (Nat.not_lt_of_ge hc hh).elim
  | traced _ ht =>
    have hg : ∀ a ∈ ([(d, x)] : List (SearchNode n)), a.1 ≤ d := by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact le_rfl
    refine ⟨_, hk, ?_⟩
    have hr := run_typed_return y m d (fanout d) ms hm (ordered_radius_mask x y d) hM ht hg v
    simpa only [List.map_cons, List.map_nil, radiusRoot] using hr

set_option maxRecDepth 1024 in
/- Embed the clean radius return into another host. Unrelated caller tapes are framed. -/
theorem run_radius_return_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : HostK => Bool) Γ) (φ : HostLab → A) {M : A → TM2.Stmt Γ A Bool}
    (hprog : Embeds E φ callableHost M) (x y : Perm (Fin n)) (d : ℕ)
    (hc : (disagreement x y).card ≤ 3 * d) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (DepthFirst.ready [radiusRoot x y d] v : HostCfg).stk S) :
    let ps := [radiusRoot x y d]
    let m := ClosestShortSetup.neighborhoodWord d x y
    let T := localTime (bitEncode (permWord y)).length n d
    ∃ k U, k ≤ visitCap d ∧ RunLe M (component.haltTime (DepthFirst.frames ps).length
      (payloadBound y m d) (childBound y m d (fanout d)) T k)
      ⟨some (φ .next), v, S⟩ ⟨some (φ (.emit (radiusTest d x y))), false, U⟩ ∧
      Frame E S U ∧ Agree E (fun _ => []) U := by
  obtain ⟨k, hk, hr⟩ := run_radius_return x y d hc v
  obtain ⟨U, hU, ha, hf⟩ := runLe_embed φ hprog hr hS
  exact ⟨k, U, hk, hU, hf, ha⟩

end Cslib.Complexity.ClosestShortInner
