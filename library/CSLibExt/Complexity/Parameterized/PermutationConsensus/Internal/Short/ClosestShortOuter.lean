/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortOuterControl

@[expose] public section

/-! # LocalRun correctness of the canonical outer short classifier -/

namespace Cslib.Complexity.ClosestShortOuter

open Turing Function MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PermutationConsensus.ClosestSearch (permWord length_permWord)
open PermutationConsensus.ClosestSearch.ShortLocalTrace
open DepthFirst.Typed (encodeOutcome)

set_option autoImplicit false

variable {J A : Type} [DecidableEq J] (P : ClosestOuterRowScan.Inner J A)

/- The numerical and semantic assumptions on the concrete radius-checker plug-in. -/
structure Correct (n d : ℕ) : Prop where
  /- Canonical permutation words of this degree and radius are valid inner calls. -/
  domain : ∀ x y : Equiv.Perm (Fin n), P.Domain (permWord x) (permWord y) d
  /- Its result is the checked short-metric radius test. -/
  radius : ∀ x y : Equiv.Perm (Fin n), P.radius (permWord x) (permWord y) d = radiusTest d x y

private theorem firstFailure_eq {n d : ℕ} (h : Correct P n d) (x : Equiv.Perm (Fin n))
    (ys : List (Equiv.Perm (Fin n))) :
    ClosestOuterRowScan.firstFailing P (permWord x) d (ys.map permWord) =
      (firstFailure d x ys).map permWord := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases hr : radiusTest d x y <;>
      simp [ClosestOuterRowScan.firstFailing, firstFailure, h.radius, hr] at ih ⊢

private theorem children_eq {n : ℕ} (x y : Equiv.Perm (Fin n)) (b r : ℕ) (ctx : List Bool) :
    ClosestShortChildrenWithContext.contextualChildren (permWord x)
        (ClosestShortSetup.neighborhoodWord b x y) ctx r =
      (movesNear (3 * b) (disagreement x y)).map
        (fun m => wireNode ctx (r, x * m.perm)) := by
  unfold ClosestShortChildrenWithContext.contextualChildren ClosestShortChildren.children
    ClosestShortSetup.neighborhoodWord
  rw [rowsFrom_eq_movesNear]
  simp [List.map_map, Function.comp_def, wireNode, ClosestShortChildren.payload]

variable [Fintype J] [DecidableEq A]

/- Exact per-node clock: polynomial tape work plus the charged prefix of actual inner calls. -/
def localTime {n : ℕ} (rows : List (Equiv.Perm (Fin n))) (d : ℕ) (node : SearchNode n) : ℕ :=
  let rowBits := rows.map permWord
  overhead (bitEncode (permWord node.2)).length (bitEncode rowBits).length n d node.1 +
    ClosestOuterRowScan.charge P (permWord node.2) d rowBits

/- Every in-budget canonical node reaches the actual classifier exit in the stated time, including
clean skip and exact ordered, context-framed children for an expansion. -/
theorem local_run {n d : ℕ} (spec : Correct P n d) (rows : List (Equiv.Perm (Fin n)))
    (node : SearchNode n) (hbudget : node.1 ≤ d) :
    let ctx := outerContext (rows.map permWord) d
    (component P).LocalRun (localTime P rows d node) (wireNode ctx node)
      (encodeOutcome (wireNode ctx) (outerClassify rows d node)) := by
  obtain ⟨r, x⟩ := node
  let rowsW := rows.map permWord
  let w := bitEncode rowsW
  let X := bitEncode (permWord x)
  let R := w.length
  let W := X.length
  let ctx := outerContext rowsW d
  let a : SearchNode n := (r, x)
  let input := wireNode ctx a
  let cost := ClosestOuterRowScan.charge P (permWord x) d rowsW
  let N := overhead W R n d r + cost
  have hd : ¬ d < r := Nat.not_lt.mpr hbudget
  have hdom : ∀ y ∈ rowsW, P.Domain (permWord x) y d := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact spec.domain x z
  obtain ⟨v, h₁⟩ := parse_run P rowsW d a
  have h₂ := scan_run P rowsW (permWord x) d r v hdom
  have ha : ClosestOuterRowScan.firstFailing P (permWord x) d rowsW =
      (firstFailure d x rows).map permWord := firstFailure_eq P spec x rows
  rw [ha] at h₂
  have hc : ctx.length = contextSize R d := outerContext_length rowsW d
  change (component P).LocalRun N input (encodeOutcome (wireNode ctx) (outerClassify rows d a))
  cases hf : firstFailure d x rows with
  | none =>
    have hclass : outerClassify rows d a = .yes := by simp [outerClassify, a, hd, hf]
    rw [hclass]
    simp only [encodeOutcome, DepthFirst.Component.LocalRun, DepthFirst.Component.exit]
    refine ⟨false, st P (parsed w X d r), ?_, trivial⟩
    simp only [hf, Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false,
      Option.getD_none] at h₂
    have h := h₁.trans h₂
    rw [initial_eq] at h
    apply h.mono
    change (2 * (R + d + W) + 6) + (7 * R + 3 + cost) ≤ N
    unfold N overhead
    omega
  | some y =>
    let Y := bitEncode (permWord y)
    have hY : Y.length = W := permWord_bitLength_eq y x
    simp only [hf, Option.map_some, Option.isSome_some, Option.getD_some, ite_true] at h₂
    cases r with
    | zero =>
      have hclass : outerClassify rows d a = .skip := by simp [outerClassify, a, hf]
      rw [hclass]
      simp only [encodeOutcome, DepthFirst.Component.LocalRun, DepthFirst.Component.exit]
      let s := {parsed w X d 0 with y := Y}
      have hz := fuel_zero P s false rfl
      have hl := cleanup P s false false
      have h := (((h₁.trans h₂).trans hz).trans hl)
      rw [initial_eq] at h
      refine ⟨false, fun _ => [], h.mono ?_, rfl⟩
      have hs : s.mass ≤ massCap W R n d 0 := by
        simp only [s, parsed, Data.mass, List.length_replicate, List.length_nil, hY]
        unfold massCap
        change 0 + R + d + W + W + 0 + 0 + 0 + 0 + 0 ≤ _
        omega
      change (2 * (R + d + W) + 6) + (7 * R + 3 + cost) + 1 + (s.mass + 1) ≤ N
      unfold N overhead
      omega
    | succ r =>
      let b := d + (r + 1)
      let s := {parsed w X d r with y := Y, allow := cnt true b}
      have h₃ := fuel_run P w X Y d r false
      obtain ⟨vg, h₄⟩ := setup_run P x y b s false rfl rfl rfl rfl
      have hL : (bitEncode (permWord x)).length + (bitEncode (permWord y)).length = 2 * W := by
        change W + Y.length = 2 * W
        omega
      rw [hL] at h₄
      by_cases hcut : (disagreement x y).card ≤ 3 * b
      · let m := ClosestShortSetup.neighborhoodWord b x y
        let t := {s with mask := m}
        let u := contexted t
        let g := DepthFirst.frames
          (ClosestShortChildrenWithContext.contextualChildren (permWord x) m ctx r)
        have hm : m.length = n := by simp [m, ClosestShortSetup.neighborhoodWord]
        have hlen : m.length = (permWord x).length := hm.trans (length_permWord x).symm
        have ht : u.ctx = ctx := rfl
        have hc' : ¬ 3 * (d + (r + 1)) < (disagreement x y).card := Nat.not_lt.mpr hcut
        have hclass : outerClassify rows d a = .children
            ((movesNear (3 * b) (disagreement x y)).map (fun m' => (r, x * m'.perm))) := by
          simp [outerClassify, a, b, hd, hf, hc']
          rfl
        have hg : g = DepthFirst.frames
            (((movesNear (3 * b) (disagreement x y)).map (fun m' => (r, x * m'.perm))).map
              (wireNode ctx)) := by
          unfold g m
          rw [children_eq]
          simp only [List.map_map, Function.comp_def]
        obtain ⟨v₅, h₅⟩ := context_run P t vg rfl rfl
        obtain ⟨v₆, h₆⟩ := generate_run P u m (permWord x) ctx r v₅ hlen rfl rfl rfl ht rfl
        have h₇ := cleanup P {u with out := g} true v₆
        simp only [hcut, ite_true] at h₄
        have hvisit := ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇)
        rw [initial_eq] at hvisit
        rw [hclass]
        simp only [encodeOutcome, DepthFirst.Component.LocalRun, DepthFirst.Component.exit]
        refine ⟨false, update (fun _ => []) output g, hvisit.mono ?_, ?_⟩
        · have hglen : g.length ≤ childCap W R n d r := by
            have hh := generated_length m (permWord x) rowsW d r
            rw [hm] at hh
            exact hh
          have hcap : childCap W R n d r ≤ childCap W R n d (r + 1) := by
            unfold childCap
            gcongr; omega
          have hmass : ({u with out := g} : Data).mass ≤ massCap W R n d (r + 1) := by
            simp only [u, t, s, contexted, parsed, Data.mass, List.length_replicate,
              List.length_nil, hm, hY]
            have hu : (delimit w ++ delimit (cnt true d)).length = contextSize R d := hc
            rw [hu]
            unfold massCap
            omega
          have hgen : ClosestShortChildrenWithContext.bound W n r (contextSize R d) ≤
              ClosestShortChildrenWithContext.bound W n (r + 1) (contextSize R d) := by
            unfold ClosestShortChildrenWithContext.bound ClosestShortChildren.bound
              ClosestShortChildren.positionCost ClosestShortChildren.oneCost
            gcongr <;> omega
          change (2 * (R + d + W) + 6) + (7 * R + 3 + cost) + (2 * r + 2 * d + 5) +
            ClosestShortSetup.time (2 * W) n b + (3 * (R + (cnt true d).length) + 5) +
            ClosestShortChildrenWithContext.bound W m.length r ctx.length +
            (({u with out := g} : Data).mass + 1) ≤ N
          rw [List.length_replicate, hc, hm]
          unfold N overhead
          dsimp only [b]
          omega
        · exact congrArg (update (fun _ => []) output) hg
      · let t := {s with mask := []}
        have hc' : 3 * (d + (r + 1)) < (disagreement x y).card := Nat.lt_of_not_ge hcut
        have hclass : outerClassify rows d a = .skip := by simp [outerClassify, a, hd, hf, hc']
        rw [hclass]
        simp only [encodeOutcome, DepthFirst.Component.LocalRun, DepthFirst.Component.exit]
        have hlast := cleanup P t false vg
        simp only [hcut, ite_false] at h₄
        have hvisit := ((((h₁.trans h₂).trans h₃).trans h₄).trans hlast)
        rw [initial_eq] at hvisit
        refine ⟨false, fun _ => [], hvisit.mono ?_, rfl⟩
        have hmass : t.mass ≤ massCap W R n d (r + 1) := by
          simp only [t, s, parsed, Data.mass, List.length_replicate, List.length_nil, hY]
          unfold massCap b
          change r + R + d + W + W + (d + (r + 1)) + 0 + 0 + 0 + 0 ≤ _
          omega
        change (2 * (R + d + W) + 6) + (7 * R + 3 + cost) + (2 * r + 2 * d + 5) +
          ClosestShortSetup.time (2 * W) n b + (t.mass + 1) ≤ N
        unfold N overhead
        dsimp only [b]
        omega

end Cslib.Complexity.ClosestShortOuter
