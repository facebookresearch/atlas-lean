/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import Mathlib.Tactic.FinCases

/-!
# 5-COLORABILITY OF P6-FREE GRAPHS belongs to NP

* `fiveColorabilityP6Free_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

section Helpers

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

/-- Read the payload at a fixed position in a string of frames. -/
private def payload : Nat → Bits → Bits
  | 0, s => firstFrame s
  | j + 1, s => payload j (afterFrame s)

private theorem polyPayload (j : Nat) : IsPolyTime (payload j) := by
  induction j with
  | zero => exact polyFirstFrame
  | succ j ih => exact polyAfterFrame.comp ih

private theorem payload_frames (j : Nat) (ps : List Bits) :
    decodeNat (payload j (ps.map delimit).flatten) = (ps.map decodeNat).getD j 0 := by
  induction ps generalizing j with
  | nil =>
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  | cons p ps ih =>
    cases j with
    | zero => simp [payload]
    | succ j => simpa [payload] using ih j

private theorem nat_of_decode {s : Bits} {n : Nat} (h : bitDecode s = some n) :
    decodeNat s = n := Option.some.inj h

/-- Membership of a directed pair in the encoded edge list. -/
private def hasEdge (es u v : Bits) : Bool :=
  anyF (fun uv e => decide (decodeNat (firstFrame uv) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame uv) = decodeNat (afterFrame e))) (delimit u ++ v) es

private theorem polyHasEdge {es u v : Bits → Bits} (he : IsPolyTime es)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => hasEdge (es s) (u s) (v s) := by
  unfold hasEdge
  apply polyAnyF _ (polyPack hu hv) he
  apply IsPolyTime.combine Bool.and
  · exact polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)
  · exact polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)

private theorem hasEdge_decode {es : Bits} {edges : List (Nat × Nat)}
    (he : bitDecode es = some edges) (u v : Bits) :
    hasEdge es u v = decide ((decodeNat u, decodeNat v) ∈ edges) := by
  unfold hasEdge
  rw [anyF_decode he (Q := fun e => decide (decodeNat u = e.1) && decide (decodeNat v = e.2))]
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, hmem, ha, hb⟩
      simpa only [ha, hb] using hmem
    · exact fun h => ⟨_, h, rfl, rfl⟩
  · rintro b ⟨a, c⟩ hb
    obtain ⟨ha, hc⟩ := decode_pair_fields hb
    simp [nat_of_decode ha, nat_of_decode hc]

/-- A conjunction indexed by a fixed list of polynomial-time tests. -/
private theorem polyAllFixed {α : Type} (xs : List α) {P : α → Bits → Bool}
    (hp : ∀ a, IsPolyTime (P a)) : IsPolyTime fun s => xs.all (fun a => P a s) := by
  induction xs with
  | nil => exact polyHead (polyConst [true])
  | cons a xs ih => exact IsPolyTime.combine Bool.and (hp a) ih

/-- Test all pairs of positions of a candidate ordered six-vertex path. -/
private def pathTest (es vs : Bits) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    let u := payload i.val vs
    let v := payload j.val vs
    let eq := decide (decodeNat u = decodeNat v)
    let adj := hasEdge es u v || hasEdge es v u
    (i == j || !eq) && ((!eq && adj) ==
      decide (i.val + 1 = j.val ∨ j.val + 1 = i.val))

private theorem polyPathTest {es vs : Bits → Bits} (he : IsPolyTime es)
    (hv : IsPolyTime vs) : IsPolyTime fun s => pathTest (es s) (vs s) := by
  unfold pathTest
  apply polyAllFixed
  intro i
  apply polyAllFixed
  intro j
  have hi := hv.comp (polyPayload i.val)
  have hj := hv.comp (polyPayload j.val)
  have hne := polyNotB (polyNatEq hi hj)
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.or (polyHead (polyConst [i == j])) hne)
    (IsPolyTime.combine (· == ·)
      (IsPolyTime.combine Bool.and hne
        (IsPolyTime.combine Bool.or (polyHasEdge he hi hj) (polyHasEdge he hj hi)))
      (polyHead (polyConst [decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)])))

/-- A vertex occurs at an endpoint of one of the listed edges. -/
private def IsEndpoint (edges : List (Nat × Nat)) (v : Nat) : Prop :=
  ∃ e ∈ edges, v = e.1 ∨ v = e.2

private theorem pathTest_spec {es : Bits} {edges : List (Nat × Nat)}
    (he : bitDecode es = some edges) (ps : List Bits) :
    pathTest es (ps.map delimit).flatten = true ↔
      let v := fun i : Fin 6 => (ps.map decodeNat).getD i.val 0
      Function.Injective v ∧ ∀ i j,
        (v i ≠ v j ∧ ((v i, v j) ∈ edges ∨ (v j, v i) ∈ edges)) ↔
          (SimpleGraph.pathGraph 6).Adj i j := by
  simp only [pathTest, List.all_eq_true, List.mem_finRange, true_implies,
    hasEdge_decode he, payload_frames, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  have hAdj (a : Bool) (c : Prop) [Decidable c] :
      a = decide c ↔ ((a = true) ↔ c) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [hAdj, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, SimpleGraph.pathGraph_adj]
  constructor
  · intro h
    exact ⟨fun i j hij => (h i j).1.resolve_right (fun hn => hn hij), fun i j => (h i j).2⟩
  · rintro ⟨hinj, hadj⟩ i j
    refine ⟨?_, hadj i j⟩
    by_cases h : i = j
    · exact Or.inl h
    · exact Or.inr fun he => h (hinj he)

/-- Check the predicate after prepending every possible sequence of endpoints. -/
private def allEndpointTuples (P : Bits → Bits → Bool) : Nat → Bits → Bits → Bool
  | 0, es, vs => P es vs
  | k + 1, es, vs =>
    allF (fun c e =>
      allEndpointTuples P k (firstFrame c) (delimit (firstFrame e) ++ afterFrame c) &&
      allEndpointTuples P k (firstFrame c) (delimit (afterFrame e) ++ afterFrame c))
      (delimit es ++ vs) es

private theorem polyAllEndpointTuples {P : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) (k : Nat) :
    IsPolyTime fun s => allEndpointTuples P k (firstFrame s) (afterFrame s) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    unfold allEndpointTuples
    apply polyAllF _ (polyPack polyFirstFrame polyAfterFrame) polyFirstFrame
    apply IsPolyTime.combine Bool.and
    · have h := (polyPack (polyFirstFrame.comp polyFirstFrame)
          (polyPack (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame))).comp
          ih
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
    · have h := (polyPack (polyFirstFrame.comp polyFirstFrame)
          (polyPack (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))).comp
          ih
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem allEndpointTuples_spec {es : Bits} {edges : List (Nat × Nat)}
    (he : bitDecode es = some edges) {P : Bits → Bits → Bool} {Q : List Nat → Prop}
    (hp : ∀ ps : List Bits, P es (ps.map delimit).flatten = true ↔ Q (ps.map decodeNat))
    (k : Nat) (ps : List Bits) :
    allEndpointTuples P k es (ps.map delimit).flatten = true ↔
      ∀ vs : List Nat, vs.length = k → (∀ v ∈ vs, IsEndpoint edges v) →
        Q (vs.reverse ++ ps.map decodeNat) := by
  induction k generalizing ps with
  | zero => simpa [allEndpointTuples] using hp ps
  | succ k ih =>
    have hstep (p : Bits) :
        allEndpointTuples P k es (delimit p ++ (ps.map delimit).flatten) = true ↔
          ∀ vs : List Nat, vs.length = k → (∀ v ∈ vs, IsEndpoint edges v) →
            Q (vs.reverse ++ decodeNat p :: ps.map decodeNat) := ih (p :: ps)
    rw [allEndpointTuples, allF_decode he (Q := fun e =>
      allEndpointTuples P k es ((delimit (bitEncode e.1)) ++ (ps.map delimit).flatten) &&
      allEndpointTuples P k es ((delimit (bitEncode e.2)) ++ (ps.map delimit).flatten))]
    · simp only [List.all_eq_true, Bool.and_eq_true]
      simp only [hstep, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
      constructor
      · intro h vs hlen hvs
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
          obtain ⟨e, he', hv | hv⟩ := hvs v (by simp)
          all_goals
            subst v
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          · exact (h e he').1 vs (by simpa using hlen) (fun w hw => hvs w (by simp [hw]))
          · exact (h e he').2 vs (by simpa using hlen) (fun w hw => hvs w (by simp [hw]))
      · intro h e he'
        have cons (v : Nat) (hv : IsEndpoint edges v) (vs : List Nat) (hlen : vs.length = k)
            (hvs : ∀ w ∈ vs, IsEndpoint edges w) : Q (vs.reverse ++ v :: ps.map decodeNat) := by
          have hh := h (v :: vs) (by simp [hlen]) (by simpa using And.intro hv hvs)
          simpa using hh
        exact ⟨cons _ ⟨e, he', Or.inl rfl⟩, cons _ ⟨e, he', Or.inr rfl⟩⟩
    · rintro b ⟨u, v⟩ hb
      obtain ⟨hu, hv⟩ := decode_pair_fields hb
      rw [Bool.eq_iff_iff]
      simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, hstep,
        nat_of_decode hu, nat_of_decode hv, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]

private theorem endpoint_lt {n K v : Nat} {edges : List (Nat × Nat)}
    (hw : GraphColoring.WellFormed (n, edges, K)) (hv : IsEndpoint edges v) : v < n := by
  obtain ⟨e, he, h | h⟩ := hv
  · exact h ▸ (hw.2 e he).1
  · exact h ▸ (hw.2 e he).2.1

private theorem embedding_endpoint {i : GraphColoringInstance}
    (f : SimpleGraph.pathGraph 6 ↪g Graph i) (j : Fin 6) :
    IsEndpoint i.2.1 (f j).val := by
  have hn : ∃ k, (SimpleGraph.pathGraph 6).Adj j k := by
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
  obtain ⟨k, hk⟩ := hn
  have h := f.map_rel_iff.mpr hk
  change f j ≠ f k ∧
    (((f j).val, (f k).val) ∈ i.2.1 ∨ ((f k).val, (f j).val) ∈ i.2.1) at h
  exact h.2.elim (fun he => ⟨_, he, Or.inl rfl⟩) (fun he => ⟨_, he, Or.inr rfl⟩)

private theorem getD_ofFn {n : Nat} (f : Fin n → Nat) (j : Fin n) :
    (List.ofFn f).getD j.val 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem pathFree_spec {es : Bits} {i : GraphColoringInstance}
    (he : bitDecode es = some i.2.1) (hw : GraphColoring.WellFormed i) :
    allEndpointTuples (fun e v => !pathTest e v) 6 es [] = true ↔
      ¬ (SimpleGraph.pathGraph 6).IsIndContained (Graph i) := by
  let good (vs : List Nat) : Prop :=
    let v := fun j : Fin 6 => vs.getD j.val 0
    Function.Injective v ∧ ∀ a b,
      (v a ≠ v b ∧ ((v a, v b) ∈ i.2.1 ∨ (v b, v a) ∈ i.2.1)) ↔
        (SimpleGraph.pathGraph 6).Adj a b
  have hp (ps : List Bits) :
      (!pathTest es (ps.map delimit).flatten) = true ↔ ¬ good (ps.map decodeNat) := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, pathTest_spec he]
  rw [show ([] : Bits) = (([] : List Bits).map delimit).flatten from rfl]
  rw [allEndpointTuples_spec he (Q := fun vs => ¬ good vs) hp]
  simp only [List.map_nil, List.append_nil]
  constructor
  · intro hall hsub
    obtain ⟨f⟩ := hsub
    let vs := List.ofFn fun j : Fin 6 => (f j).val
    have hm (v : Nat) (hv : v ∈ vs.reverse) : IsEndpoint i.2.1 v := by
      simp only [List.mem_reverse, vs, List.mem_ofFn] at hv
      obtain ⟨j, rfl⟩ := hv
      exact embedding_endpoint f j
    apply hall vs.reverse (by simp [vs]) hm
    rw [List.reverse_reverse]
    constructor
    · intro a b h
      apply f.injective
      exact Fin.ext (by simpa only [vs, getD_ofFn] using h)
    · intro a b
      have hh := f.map_rel_iff (a := a) (b := b)
      change (f a ≠ f b ∧ _) ↔ _ at hh
      simpa only [vs, getD_ofFn, ne_eq, Fin.ext_iff] using hh
  · intro hn vs hlen hvs hgood
    apply hn
    let v := fun j : Fin 6 => vs.reverse.getD j.val 0
    have hv (j : Fin 6) : v j < i.1 := by
      apply endpoint_lt (n := i.1) (K := i.2.2) hw
      apply hvs
      rw [← List.mem_reverse]
      have hj : j.val < vs.reverse.length := by simp [hlen]
      rw [show v j = vs.reverse[j.val] from List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    refine ⟨{ toFun := fun j => ⟨v j, hv j⟩
              inj' := fun a b h => hgood.1 (congrArg Fin.val h)
              map_rel_iff' := ?_ }⟩
    intro a b
    change ((⟨v a, hv a⟩ : Fin i.1) ≠ ⟨v b, hv b⟩ ∧
      ((v a, v b) ∈ i.2.1 ∨ (v b, v a) ∈ i.2.1)) ↔ _
    simpa only [ne_eq, Fin.mk.injEq] using hgood.2 a b

/-- Check the color bound and the absence of an induced six-vertex path. -/
private def restriction (x : Bits) : Bool :=
  let fields := afterFrame x
  let es := firstFrame fields
  decide (decodeNat (afterFrame fields) = 5) &&
    allEndpointTuples (fun e v => !pathTest e v) 6 es []

private theorem polyRestriction : IsPolyTime restriction := by
  unfold restriction
  apply IsPolyTime.combine Bool.and
  · have h := polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyConst (encodeNat 5))
    simpa only [Function.comp_def, decode_encodeNat] using h
  · have htest := polyAllEndpointTuples (P := fun e v => !pathTest e v)
        (polyNotB (polyPathTest polyFirstFrame polyAfterFrame)) 6
    have h := (polyPack (polyAfterFrame.comp polyFirstFrame) (polyConst [])).comp htest
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem decision_eq (x : Bits) :
    fiveColorabilityP6FreeDec x = (restriction x && GraphColoring.graphColoringDec x) := by
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp [fiveColorabilityP6FreeDec, GraphColoring.graphColoringDec, hd]
  | some i =>
    have hf : fiveColorabilityP6FreeDec x = true ↔
        WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
      simp only [fiveColorabilityP6FreeDec, hd, decide_eq_true_eq]
    have hg : GraphColoring.graphColoringDec x = true ↔
        GraphColoring.WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
      simp only [GraphColoring.graphColoringDec, hd, decide_eq_true_eq]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, hf, hg]
    obtain ⟨n, es, K⟩ := i
    by_cases hw : GraphColoring.WellFormed (n, es, K)
    · obtain ⟨-, hr⟩ := decode_pair_fields hd
      obtain ⟨he, hk⟩ := decode_pair_fields hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, restriction,
        nat_of_decode hk, pathFree_spec he hw, WellFormed, hw, true_and]
    · simp [WellFormed, hw]

end Helpers

/-- **5-COLORABILITY OF P6-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem fiveColorabilityP6Free_mem_NP :
    fiveColorabilityP6FreeDec ∈ Cslib.Complexity.NP := by
  open ComplexityTheory GraphColoring.Verification in
  refine ⟨witnessBound, fun q => restriction q.1 && gcCheck q.1 q.2,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair
      (Cslib.Complexity.isPolyTime_fst.comp polyRestriction) isPolyTime_gcCheck, ?_⟩
  intro x
  rw [decision_eq, Bool.and_eq_true, graphColoringDec_iff]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hr, w, hw, hc⟩
    exact ⟨w, hw, hr, hc⟩
  · rintro ⟨w, hw, hr, hc⟩
    exact ⟨hr, w, hw, hc⟩

end MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free
