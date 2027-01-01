/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.ACGateBridge
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

-- Polynomial-time membership of the Circuit Value Problem (`cvpDec ∈ P`).
--
-- The decider tests canonical decodability of `(n, C, a)` via `PolyDecodable`, checks that
-- `a.length = n` with `frameCountEq`, and iterates one polynomial-time gate-evaluation step over
-- the encoded gate list `C` while maintaining the accumulated gate values and well-formedness.

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Classes
open Cslib.Complexity.PolynomialEncoding (blocks_decode_sound decode_list_delimit)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyScan scan)
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Bits := List Bool

-- Helper: test whether a raw bit string is a single complete frame `delimit p`.
private def isSingleFrame (r : Bits) : Bool :=
  !r.isEmpty && (afterFrame r).isEmpty

private theorem polyIsSingleFrame {r : Bits → Bits} (hr : IsPolyTime r) :
    IsPolyTime fun s => isSingleFrame (r s) :=
  combine Bool.and (polyNotB (hr.comp polyIsEmpty)) ((hr.comp polyAfterFrame).comp polyIsEmpty)

-- Look up bit `j` in a framed list of booleans `xs`, returning `false` when out of bounds.
private def boolAt (j xs : Bits) : Bool :=
  (frameAt j xs).headD false

private theorem polyBoolAt {j xs : Bits → Bits} (hj : IsPolyTime j) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => boolAt (j s) (xs s) :=
  polyHead (polyFrameAt hj hxs)

private theorem boolAt_decode {xs : Bits} {bs : List Bool}
    (h : bitDecode (α := List Bool) xs = some bs) (j : Bits) :
    boolAt j xs = bs.getD (decodeNat j) false := by
  unfold boolAt
  by_cases hj : decodeNat j < bs.length
  · have hdec := frameAt_decode h hj
    rw [bool_eq_of_decode hdec]
    simp [List.getD_eq_getElem?_getD, hj]
  · change (undelimitBlocks xs).bind (List.mapM (bitDecode (α := Bool))) = some bs at h
    obtain ⟨blks, hblks, hm⟩ := Option.bind_eq_some_iff.mp h
    have hlen : blks.length = bs.length := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    have hget : blks.getD (decodeNat j) [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    have hget' : bs.getD (decodeNat j) false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    simp only [frameAt, hblks, hget, hget']
    rfl

-- Gate-level well-formedness check given encoded earlier values `vs` and encoded gate `g`.
private def gateWF (vs g : Bits) : Bool :=
  let k := firstFrame g
  let r := afterFrame g
  if decide (decodeNat k = 2) then
    if isSingleFrame r then frameLt (firstFrame r) vs else true
  else if decide (decodeNat k = 3) || decide (decodeNat k = 4) then
    allF (fun v j => frameLt j v) vs r
  else true

-- Gate-level evaluation given encoded `n`, `a`, earlier values `vs`, and encoded gate `g`.
private def gateVal (xN xA vs g : Bits) : Bool :=
  let k := firstFrame g
  let r := afterFrame g
  if decide (decodeNat k = 0) then
    isSingleFrame r && decide (decodeNat (firstFrame r) < decodeNat xN) &&
      boolAt (firstFrame r) xA
  else if decide (decodeNat k = 1) then
    isSingleFrame r && decide (decodeNat (firstFrame r) = 1)
  else if decide (decodeNat k = 2) then
    isSingleFrame r && !boolAt (firstFrame r) vs
  else if decide (decodeNat k = 3) then
    allF (fun v j => boolAt j v) vs r
  else if decide (decodeNat k = 4) then
    anyF (fun v j => boolAt j v) vs r
  else false

private theorem polyGateWF {vs g : Bits → Bits} (hvs : IsPolyTime vs) (hg : IsPolyTime g) :
    IsPolyTime fun s => gateWF (vs s) (g s) := by
  have hk : IsPolyTime fun s => firstFrame (g s) := hg.comp polyFirstFrame
  have hr : IsPolyTime fun s => afterFrame (g s) := hg.comp polyAfterFrame
  have h2 := polyNatEq hk (polyConst (encodeNat 2))
  have h3 := polyNatEq hk (polyConst (encodeNat 3))
  have h4 := polyNatEq hk (polyConst (encodeNat 4))
  have htrue : IsPolyTime fun _ : Bits => true := polyHead (polyConst [true])
  have hsingle := polyIsSingleFrame hr
  have hflt : IsPolyTime fun s => frameLt (firstFrame (afterFrame (g s))) (vs s) :=
    polyFrameLt (hr.comp polyFirstFrame) hvs
  have hall : IsPolyTime fun s => allF (fun v j => frameLt j v) (vs s) (afterFrame (g s)) :=
    polyAllF (P := fun v j => frameLt j v) (polyFrameLt polyAfterFrame polyFirstFrame) hvs hr
  have hres := polyIteB h2 (polyIteB hsingle hflt htrue)
    (polyIteB (combine Bool.or h3 h4) hall htrue)
  convert hres using 2 with s
  simp [gateWF]

private theorem polyGateVal {xN xA vs g : Bits → Bits} (hxN : IsPolyTime xN) (hxA : IsPolyTime xA)
    (hvs : IsPolyTime vs) (hg : IsPolyTime g) :
    IsPolyTime fun s => gateVal (xN s) (xA s) (vs s) (g s) := by
  have hk : IsPolyTime fun s => firstFrame (g s) := hg.comp polyFirstFrame
  have hr : IsPolyTime fun s => afterFrame (g s) := hg.comp polyAfterFrame
  have hr0 : IsPolyTime fun s => firstFrame (afterFrame (g s)) := hr.comp polyFirstFrame
  have h0 := polyNatEq hk (polyConst (encodeNat 0))
  have h1 := polyNatEq hk (polyConst (encodeNat 1))
  have h2 := polyNatEq hk (polyConst (encodeNat 2))
  have h3 := polyNatEq hk (polyConst (encodeNat 3))
  have h4 := polyNatEq hk (polyConst (encodeNat 4))
  have hsingle := polyIsSingleFrame hr
  have hfalse : IsPolyTime fun _ : Bits => false := polyHead (polyConst [false])
  have hc0 := combine Bool.and (combine Bool.and hsingle (polyNatLt hr0 hxN)) (polyBoolAt hr0 hxA)
  have hc1 := combine Bool.and hsingle (polyNatEq hr0 (polyConst (encodeNat 1)))
  have hc2 := combine Bool.and hsingle (polyNotB (polyBoolAt hr0 hvs))
  have hc3 := polyAllF (P := fun v j => boolAt j v)
    (polyBoolAt polyAfterFrame polyFirstFrame) hvs hr
  have hc4 := polyAnyF (P := fun v j => boolAt j v)
    (polyBoolAt polyAfterFrame polyFirstFrame) hvs hr
  have hres := polyIteB h0 hc0 (polyIteB h1 hc1 (polyIteB h2 hc2
    (polyIteB h3 hc3 (polyIteB h4 hc4 hfalse))))
  convert hres using 2 with s
  simp [gateVal]

private theorem isSingleFrame_of_list {α : Type} [BitstringEncoding α] {r : Bits} {xs : List α}
    (h : bitDecode (α := List α) r = some xs) :
    isSingleFrame r = decide (xs.length = 1) := by
  change (undelimitBlocks r).bind (List.mapM (bitDecode (α := α))) = some xs at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  have hlen : bs.length = xs.length := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  rw [blocks_decode_sound hbs]
  cases bs with
  | nil => simp [isSingleFrame, ← hlen]
  | cons p rest =>
    cases rest with
    | nil =>
      have hne : (delimit p).isEmpty = false := by cases p <;> rfl
      have haf : afterFrame (delimit p) = [] := by
        simpa using afterFrame_delimit p []
      simp [isSingleFrame, hne, haf, ← hlen]
    | cons q rest' =>
      have hne1 : (delimit p ++ (delimit q ++ (rest'.map delimit).flatten)).isEmpty = false := by
        cases p <;> rfl
      have hne2 : (delimit q ++ (rest'.map delimit).flatten).isEmpty = false := by
        cases q <;> rfl
      simp [isSingleFrame, hne1, hne2, ← hlen]

private theorem firstFrame_of_singleton_list {α : Type} [BitstringEncoding α] {r : Bits} {a : α}
    (h : bitDecode (α := List α) r = some [a]) :
    bitDecode (α := α) (firstFrame r) = some a := by
  change (undelimitBlocks r).bind (List.mapM (bitDecode (α := α))) = some [a] at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  cases hfa with
  | cons hp hnil =>
    rename_i p _
    cases hnil
    rw [blocks_decode_sound hbs]
    simpa [List.append_nil] using (show bitDecode (firstFrame (delimit p ++ [])) = some a by
      rw [firstFrame_delimit]; exact hp)

private theorem gateWF_decode {n : ℕ} {vsB gB : Bits} {vs : List Bool} {g : ℕ × List ℕ}
    (hvs : bitDecode (α := List Bool) vsB = some vs)
    (hg : bitDecode (α := ℕ × List ℕ) gB = some g) :
    gateWF vsB gB = true ↔ ∀ a ∈ gateInputs (acGateOfPair (n := n) g), a < vs.length := by
  obtain ⟨kind, refs⟩ := g
  obtain ⟨hk, hr⟩ := decode_pair_fields hg
  have hk' : decodeNat (firstFrame gB) = kind := Option.some.inj hk
  have hsingle := isSingleFrame_of_list hr
  unfold gateWF
  dsimp only
  rw [hk', hsingle]
  cases kind with
  | zero =>
    cases refs with
    | nil => simp [acGateOfPair, gateInputs]
    | cons i rest =>
      cases rest with
      | nil => by_cases hi : i < n <;> simp [acGateOfPair, gateInputs, hi]
      | cons _ _ => simp [acGateOfPair, gateInputs]
  | succ k1 =>
    cases k1 with
    | zero =>
      cases refs with
      | nil => simp [acGateOfPair, gateInputs]
      | cons b rest => cases rest <;> simp [acGateOfPair, gateInputs]
    | succ k2 =>
      cases k2 with
      | zero =>
        simp only [decide_true, ite_true]
        cases refs with
        | nil => simp [acGateOfPair, gateInputs]
        | cons a rest =>
          cases rest with
          | nil =>
            have ha : decodeNat (firstFrame (afterFrame gB)) = a :=
              Option.some.inj (firstFrame_of_singleton_list hr)
            simp [acGateOfPair, gateInputs, frameLt_decode hvs, ha]
          | cons _ _ => simp [acGateOfPair, gateInputs]
      | succ k3 =>
        cases k3 with
        | zero =>
          simp only [show (3 : ℕ) ≠ 2 by decide, decide_false, Bool.false_eq_true, ite_false,
            decide_true, Bool.true_or, ite_true]
          rw [allF_decode hr (Q := fun a => decide (a < vs.length)) (fun b a hb => by
            rw [frameLt_decode hvs, Option.some.inj hb])]
          simp [acGateOfPair, gateInputs]
        | succ k4 =>
          cases k4 with
          | zero =>
            simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, decide_false,
              Bool.false_eq_true, ite_false, decide_true, Bool.false_or, ite_true]
            rw [allF_decode hr (Q := fun a => decide (a < vs.length)) (fun b a hb => by
              rw [frameLt_decode hvs, Option.some.inj hb])]
            simp [acGateOfPair, gateInputs]
          | succ k5 =>
            simp [acGateOfPair, gateInputs]

private theorem gateVal_decode {n : ℕ} {xN xA vsB gB : Bits} {a : List Bool} {vs : List Bool}
    {g : ℕ × List ℕ}
    (hxN : decodeNat xN = n)
    (hxA : bitDecode (α := List Bool) xA = some a)
    (hvs : bitDecode (α := List Bool) vsB = some vs)
    (hg : bitDecode (α := ℕ × List ℕ) gB = some g) :
    gateVal xN xA vsB gB =
      gateValue vs (fun i : Fin n => a.getD i.val false) (acGateOfPair (n := n) g) := by
  obtain ⟨kind, refs⟩ := g
  obtain ⟨hk, hr⟩ := decode_pair_fields hg
  have hk' : decodeNat (firstFrame gB) = kind := Option.some.inj hk
  have hsingle := isSingleFrame_of_list hr
  unfold gateVal
  dsimp only
  rw [hk', hsingle, hxN]
  cases kind with
  | zero =>
    simp only [decide_true, ite_true]
    cases refs with
    | nil => simp [acGateOfPair, gateValue]
    | cons i rest =>
      cases rest with
      | nil =>
        have hi : decodeNat (firstFrame (afterFrame gB)) = i :=
          Option.some.inj (firstFrame_of_singleton_list hr)
        rw [boolAt_decode hxA, hi]
        by_cases hlt : i < n <;> simp [acGateOfPair, gateValue, hlt]
      | cons _ _ => simp [acGateOfPair, gateValue]
  | succ k1 =>
    cases k1 with
    | zero =>
      simp only [show (1 : ℕ) ≠ 0 by decide, decide_false, Bool.false_eq_true, ite_false,
        decide_true, ite_true]
      cases refs with
      | nil => simp [acGateOfPair, gateValue]
      | cons b rest =>
        cases rest with
        | nil =>
          have hb : decodeNat (firstFrame (afterFrame gB)) = b :=
            Option.some.inj (firstFrame_of_singleton_list hr)
          simp [acGateOfPair, gateValue, hb]
        | cons _ _ => simp [acGateOfPair, gateValue]
    | succ k2 =>
      cases k2 with
      | zero =>
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, decide_false,
          Bool.false_eq_true, ite_false, decide_true, ite_true]
        cases refs with
        | nil => simp [acGateOfPair, gateValue]
        | cons r0 rest =>
          cases rest with
          | nil =>
            have hr0 : decodeNat (firstFrame (afterFrame gB)) = r0 :=
              Option.some.inj (firstFrame_of_singleton_list hr)
            rw [boolAt_decode hvs, hr0]
            simp [acGateOfPair, gateValue]
          | cons _ _ => simp [acGateOfPair, gateValue]
      | succ k3 =>
        cases k3 with
        | zero =>
          simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, decide_false, Bool.false_eq_true, ite_false,
            decide_true, ite_true]
          rw [allF_decode hr (Q := fun r0 => vs.getD r0 false) (fun b r0 hb => by
            rw [boolAt_decode hvs, Option.some.inj hb])]
          rfl
        | succ k4 =>
          cases k4 with
          | zero =>
            simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, decide_false,
              Bool.false_eq_true, ite_false, decide_true, ite_true]
            rw [anyF_decode hr (Q := fun r0 => vs.getD r0 false) (fun b r0 hb => by
              rw [boolAt_decode hvs, Option.some.inj hb])]
            rfl
          | succ k5 =>
            simp [acGateOfPair, gateValue]

-- Loop state: `delimit [wf, last] ++ delimit xN ++ delimit xA ++ delimit remC ++ vs`.
private def evalState (wf last : Bool) (xN xA remC vs : Bits) : Bits :=
  delimit [wf, last] ++ (delimit xN ++ (delimit xA ++ (delimit remC ++ vs)))

private def evalStep (s : Bits) : Bits :=
  let flags := firstFrame s
  let s1 := afterFrame s
  let xN := firstFrame s1
  let s2 := afterFrame s1
  let xA := firstFrame s2
  let s3 := afterFrame s2
  let remC := firstFrame s3
  let vs := afterFrame s3
  if remC.isEmpty then s
  else
    let g := firstFrame remC
    let wf := flags.headD false && gateWF vs g
    let val := gateVal xN xA vs g
    evalState wf val xN xA (afterFrame remC) (vs ++ delimit [val])

private theorem length_evalStep (s : Bits) : (evalStep s).length ≤ s.length + 11 := by
  unfold evalStep
  dsimp only
  split
  · omega
  · have h0 := length_frames s
    have h1 := length_frames (afterFrame s)
    have h2 := length_frames (afterFrame (afterFrame s))
    have h3 := length_frames (afterFrame (afterFrame (afterFrame s)))
    have h4 := length_afterFrame_le (firstFrame (afterFrame (afterFrame (afterFrame s))))
    simp only [evalState, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

private theorem polyId : IsPolyTime (id : Bits → Bits) := by
  have h := polyScan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) ()
  have heq : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = id := by
    funext s
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, ih]
  rwa [heq] at h

private theorem polyEvalStep : IsPolyTime evalStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hs1 := hA
  have hxN := hs1.comp hF
  have hs2 := hs1.comp hA
  have hxA := hs2.comp hF
  have hs3 := hs2.comp hA
  have hremC := hs3.comp hF
  have hvs := hs3.comp hA
  have hg := hremC.comp hF
  have hwf := combine Bool.and (polyHead hF) (polyGateWF hvs hg)
  have hval := polyGateVal hxN hxA hvs hg
  have hbit (p : Bits → Bool) (hp : IsPolyTime p) : IsPolyTime fun s => [p s] := by
    convert polyIte hp (polyConst [true]) (polyConst [false]) using 2 with s
    cases p s <;> rfl
  have hflags := polyAppend (hbit _ hwf) (hbit _ hval)
  have hvs' := polyAppend hvs ((hbit _ hval).comp polyDelimit)
  have hbody := polyPack hflags (polyPack hxN (polyPack hxA (polyPack (hremC.comp hA) hvs')))
  have hres := polyIte (hremC.comp polyIsEmpty) polyId hbody
  convert hres using 2 with s
  simp [evalStep, evalState]

private theorem evalStep_state (wf last : Bool) (xN xA remC vs : Bits) :
    evalStep (evalState wf last xN xA remC vs) =
      if remC.isEmpty then evalState wf last xN xA remC vs
      else
        let g := firstFrame remC
        let wf' := wf && gateWF vs g
        let val := gateVal xN xA vs g
        evalState wf' val xN xA (afterFrame remC) (vs ++ delimit [val]) := by
  simp [evalStep, evalState]

private theorem bitEncode_bool_append (vs : List Bool) (v : Bool) :
    bitEncode (vs ++ [v]) = bitEncode vs ++ delimit [v] := by
  change (((vs ++ [v]).map fun b => [b]).map delimit).flatten =
    ((vs.map fun b => [b]).map delimit).flatten ++ delimit [v]
  simp

private def wellFormedFrom {n : ℕ} (base : ℕ) (Q : List (ACGate n)) : Prop :=
  ∀ j (hj : j < Q.length), ∀ a ∈ gateInputs (Q[j]'hj), a < base + j

private theorem wellFormedFrom_cons {n : ℕ} (base : ℕ) (g : ACGate n) (Q : List (ACGate n)) :
    wellFormedFrom base (g :: Q) ↔
      (∀ a ∈ gateInputs g, a < base) ∧ wellFormedFrom (base + 1) Q := by
  constructor
  · intro h
    refine ⟨fun a ha => by simpa using h 0 (Nat.zero_lt_succ _) a ha, fun j hj a ha => ?_⟩
    have := h (j + 1) (Nat.succ_lt_succ hj) a ha
    simpa [Nat.add_assoc, Nat.add_comm 1] using this
  · rintro ⟨hg, hQ⟩ j hj a ha
    cases j with
    | zero => simpa using hg a ha
    | succ j =>
      have := hQ j (Nat.lt_of_succ_lt_succ hj) a ha
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

open Classical in
private theorem evalStep_iterate {n : ℕ} {xN xA : Bits} {a : List Bool}
    (hxN : decodeNat xN = n) (hxA : bitDecode (α := List Bool) xA = some a) :
    ∀ (k : ℕ) (wf last : Bool) (remC : Bits) (Q : List (ℕ × List ℕ)) (vs : List Bool),
      bitDecode (α := List (ℕ × List ℕ)) remC = some Q →
      Q.length ≤ k →
      let assign : Fin n → Bool := fun i => a.getD i.val false
      let res := Q.foldl (fun acc g => acc ++ [gateValue acc assign (acGateOfPair (n := n) g)]) vs
      evalStep^[k] (evalState wf last xN xA remC (bitEncode vs)) =
        evalState
          (wf && decide (wellFormedFrom vs.length (Q.map (acGateOfPair (n := n)))))
          (if Q.isEmpty then last else res.getLast?.getD false)
          xN xA [] (bitEncode res) := by
  intro k
  induction k with
  | zero =>
    intro wf last remC Q vs hQ hlen
    have hnil : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hrem : remC = [] := by
      change (undelimitBlocks remC).bind (List.mapM (bitDecode (α := ℕ × List ℕ))) = some [] at hQ
      obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hQ
      have hbl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
      rw [blocks_decode_sound hbs, List.eq_nil_of_length_eq_zero hbl]
      rfl
    subst hrem
    simp [wellFormedFrom]
  | succ k ih =>
    intro wf last remC Q vs hQ hlen
    cases Q with
    | nil =>
      have hrem : remC = [] := by
        change (undelimitBlocks remC).bind (List.mapM (bitDecode (α := ℕ × List ℕ))) = some [] at hQ
        obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hQ
        have hbl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
        rw [blocks_decode_sound hbs, List.eq_nil_of_length_eq_zero hbl]
        rfl
      subst hrem
      have hfix : evalStep (evalState wf last xN xA [] (bitEncode vs)) =
          evalState wf last xN xA [] (bitEncode vs) := by
        simp [evalStep_state]
      rw [Function.iterate_fixed hfix]
      simp [wellFormedFrom]
    | cons g Q' =>
      change (undelimitBlocks remC).bind (List.mapM (bitDecode (α := ℕ × List ℕ))) =
        some (g :: Q') at hQ
      obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hQ
      have hfa := List.mapM_eq_some_iff_forall₂.mp hm
      cases hfa with
      | cons hg hrest =>
        rename_i p ps
        have hremEq : remC = delimit p ++ (ps.map delimit).flatten := blocks_decode_sound hbs
        have hremNe : remC.isEmpty = false := by
          rw [hremEq]; cases p <;> rfl
        have hremAfter : afterFrame remC = (ps.map delimit).flatten := by
          rw [hremEq, afterFrame_delimit]
        have hremFirst : firstFrame remC = p := by
          rw [hremEq, firstFrame_delimit]
        have hQ' : bitDecode (α := List (ℕ × List ℕ)) (afterFrame remC) = some Q' := by
          rw [hremAfter]
          change (undelimitBlocks (ps.map delimit).flatten).bind
            (List.mapM (bitDecode (α := ℕ × List ℕ))) = some Q'
          rw [undelimitBlocks_flatten_delimit, Option.bind_some]
          exact List.mapM_eq_some_iff_forall₂.mpr hrest
        rw [Function.iterate_succ_apply, evalStep_state]
        simp only [hremNe, Bool.false_eq_true, ite_false]
        rw [hremFirst]
        have hwfEq : gateWF (bitEncode vs) p =
            decide (∀ r ∈ gateInputs (acGateOfPair (n := n) g), r < vs.length) := by
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          exact gateWF_decode (bitDecode_bitEncode vs) hg
        have hvalEq : gateVal xN xA (bitEncode vs) p =
            gateValue vs (fun i : Fin n => a.getD i.val false) (acGateOfPair (n := n) g) :=
          gateVal_decode hxN hxA (bitDecode_bitEncode vs) hg
        rw [hwfEq, hvalEq, ← bitEncode_bool_append]
        have ih' := ih (wf && decide (∀ r ∈ gateInputs (acGateOfPair (n := n) g), r < vs.length))
          (gateValue vs (fun i : Fin n => a.getD i.val false) (acGateOfPair (n := n) g))
          (afterFrame remC) Q'
          (vs ++ [gateValue vs (fun i : Fin n => a.getD i.val false) (acGateOfPair (n := n) g)])
          hQ' (by simp at hlen; omega)
        rw [ih']
        simp only [List.length_append, List.length_singleton, List.map_cons, wellFormedFrom_cons,
          Bool.decide_and, Bool.and_assoc, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          List.foldl_cons]
        congr 1
        cases Q' with
        | nil => simp
        | cons _ _ => simp

-- The polynomial-time decision procedure for CVP.
private def cvpCheck (x : Bits) : Bool :=
  let valid := (bitDecode (α := ℕ × List (ℕ × List ℕ) × List Bool) x).isSome
  let xN := firstFrame x
  let xC := firstFrame (afterFrame x)
  let xA := afterFrame (afterFrame x)
  let init := evalState true false xN xA xC []
  let final := evalStep^[(bitEncode init).length + 1] init
  let flags := firstFrame final
  valid && frameCountEq xN xA && flags.headD false && flags.tail.headD false

private theorem polyCvpCheck : IsPolyTime cvpCheck := by
  have hdec : PolyDecodable (ℕ × List (ℕ × List ℕ) × List Bool) :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list polyDecodable_nat)))
        (polyDecodable_list polyDecodable_bool))
  have hvalid : IsPolyTime fun x : Bits =>
      (bitDecode (α := ℕ × List (ℕ × List ℕ) × List Bool) x).isSome :=
    hdec id polyId
  have hxN := polyFirstFrame
  have hxC := polyAfterFrame.comp polyFirstFrame
  have hxA := polyAfterFrame.comp polyAfterFrame
  have hinit' : IsPolyTime fun x : Bits =>
      evalState true false (firstFrame x) (afterFrame (afterFrame x))
        (firstFrame (afterFrame x)) [] :=
    polyPack (polyConst [true, false]) (polyPack hxN (polyPack hxA (polyPack hxC (polyConst []))))
  have hiter := IsPolyTime.iterate polyEvalStep 33 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_evalStep s
    omega
  have hfinal := hinit'.comp hiter
  have hflags := hfinal.comp polyFirstFrame
  have hcnt := polyFrameCountEq hxN hxA
  exact combine Bool.and
    (combine Bool.and (combine Bool.and hvalid hcnt) (polyHead hflags))
    (polyHead (hflags.comp polyTail))

open Classical in
private theorem cvpCheck_eq (x : Bits) :
    cvpCheck x =
      match bitDecode (α := ℕ × List (ℕ × List ℕ) × List Bool) x with
      | some i =>
        decide (WellFormedCircuit (i.2.1.map (acGateOfPair (n := i.1))) ∧
          i.2.2.length = i.1 ∧
          (circuitEval (i.2.1.map (acGateOfPair (n := i.1)))
            (fun j => i.2.2.getD j.val false)).getLast? = some true)
      | none => false := by
  unfold cvpCheck
  dsimp only
  cases hx : bitDecode (α := ℕ × List (ℕ × List ℕ) × List Bool) x with
  | none => simp
  | some i =>
    rcases i with ⟨n, C, a⟩
    obtain ⟨hxN, hxCA⟩ := decode_pair_fields hx
    obtain ⟨hxC, hxA⟩ := decode_pair_fields hxCA
    have hn : decodeNat (firstFrame x) = n := Option.some.inj hxN
    have hcnt : frameCountEq (firstFrame x) (afterFrame (afterFrame x)) =
        decide (a.length = n) := by
      rw [frameCountEq_decode hxA, hn]
    have hlenC : C.length ≤ (bitEncode (evalState true false (firstFrame x)
        (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) [])).length + 1 := by
      have h1 := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hxC
      rw [length_bitEncode_bits]
      simp only [evalState, List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
    have hrun := evalStep_iterate hn hxA
      ((bitEncode (evalState true false (firstFrame x) (afterFrame (afterFrame x))
        (firstFrame (afterFrame x)) [])).length + 1)
      true false (firstFrame (afterFrame x)) C [] hxC hlenC
    change evalStep^[_] (evalState true false (firstFrame x) (afterFrame (afterFrame x))
      (firstFrame (afterFrame x)) []) = _ at hrun
    rw [hrun]
    simp only [Option.isSome_some, Bool.true_and, hcnt, evalState, firstFrame_delimit,
      List.headD_cons, List.tail_cons]
    have hwfEq : wellFormedFrom 0 (C.map (acGateOfPair (n := n))) ↔
        WellFormedCircuit (C.map (acGateOfPair (n := n))) := by
      simp [wellFormedFrom, WellFormedCircuit]
    have hresEq : C.foldl (fun acc g => acc ++ [gateValue acc (fun j : Fin n => a.getD j.val false)
        (acGateOfPair (n := n) g)]) [] =
        circuitEval (C.map (acGateOfPair (n := n))) (fun j : Fin n => a.getD j.val false) := by
      simp [circuitEval, List.foldl_map]
    have hlast : (if C.isEmpty then false else
        (circuitEval (C.map (acGateOfPair (n := n)))
          (fun j : Fin n => a.getD j.val false)).getLast?.getD false) =
        decide ((circuitEval (C.map (acGateOfPair (n := n)))
          (fun j : Fin n => a.getD j.val false)).getLast? = some true) := by
      cases C with
      | nil => simp [circuitEval]
      | cons g rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
        have hlen : (circuitEval ((g :: rest).map (acGateOfPair (n := n)))
            (fun j : Fin n => a.getD j.val false)).length = rest.length + 1 := by
          rw [length_circuitEval, List.length_map, List.length_cons]
        cases hl : (circuitEval ((g :: rest).map (acGateOfPair (n := n)))
            (fun j : Fin n => a.getD j.val false)).getLast? with
        | none =>
          exfalso
          have hnil := List.getLast?_eq_none_iff.mp hl
          rw [hnil, List.length_nil] at hlen
          omega
        | some b => cases b <;> rfl
    rw [hresEq, hlast, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil]
    rw [hwfEq]
    tauto

open Classical in
theorem cvp_mem_P :
    (fun x : List Bool =>
      match bitDecode (α := ℕ × List (ℕ × List ℕ) × List Bool) x with
      | some i =>
        decide (WellFormedCircuit (i.2.1.map (acGateOfPair (n := i.1))) ∧
          i.2.2.length = i.1 ∧
          (circuitEval (i.2.1.map (acGateOfPair (n := i.1)))
            (fun j => i.2.2.getD j.val false)).getLast? = some true)
      | none => false) ∈ MetaMathlibExt.ComplexityTheory.P := by
  change IsPolyTime _
  convert polyCvpCheck using 1
  funext x
  exact (cvpCheck_eq x).symm

end MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal
