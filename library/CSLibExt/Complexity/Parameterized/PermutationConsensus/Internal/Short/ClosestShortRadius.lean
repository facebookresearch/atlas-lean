/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortInnerReturn
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.ClosestOuterRowScan
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames

/-! # Closest Short Radius -/

@[expose] public section

namespace Cslib.Complexity.ClosestShortRadius

open Cslib.Complexity.Internal
open Turing Equiv Function PolynomialEncoding ClosestValidityTools
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord)
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
  (radiusTest disagreement innerContext wireNode)

set_option autoImplicit false

/- Framing visits these three fields in the order used by the inner wire format. -/
inductive Field | target | mask | candidate
  deriving DecidableEq

instance : Fintype Field := Fintype.ofList [.target, .mask, .candidate] (by intro f; cases f <;>
  decide)

/- Setup, callable host, and the transient framing workspace. -/
inductive K | setup (k : ClosestShortSetup.K) | inner (k : ClosestShortInner.HostK)
  | temp | payload | acc
  deriving DecidableEq, Fintype

/- A failed cutoff returns immediately; otherwise build one framed root and enter the inner host. -/
inductive Lab | setup (l : ClosestShortSetup.Lab) | inner (l : ClosestShortInner.HostLab)
  | copy (f : Field) | back (f : Field) | emit (f : Field) | copyBudget | backBudget
  | makePayload | makeFrame | pending | clearMask | exit (b : Bool)
  deriving DecidableEq, Fintype

abbrev candidate : K := .setup (.pos (.source .a))
abbrev tested : K := .setup (.pos (.source .b))
abbrev budget : K := .setup .allowance
abbrev maskStack : K := .setup (.near .output)
abbrev entry : Lab := .setup ClosestShortSetup.start

def source : Field → K
  | .target => tested
  | .mask => maskStack
  | .candidate => candidate

def after : Field → Lab
  | .target => .copy .mask
  | .mask => .copy .candidate
  | .candidate => .copyBudget

def setupEmb : SEmb (fun _ : ClosestShortSetup.K => Bool) (fun _ : K => Bool) where
  e := K.setup
  inj _ _ h := K.setup.inj h
  ι _ := Equiv.refl Bool

def innerEmb : SEmb (fun _ : ClosestShortInner.HostK => Bool) (fun _ : K => Bool) where
  e := K.inner
  inj _ _ h := K.inner.inj h
  ι _ := Equiv.refl Bool

def setupLabel : ClosestShortSetup.Lab → Lab
  | .done false => .exit false
  | .done true => .copy .target
  | l => .setup l

def innerLabel : ClosestShortInner.HostLab → Lab
  | .emit b => .exit b
  | l => .inner l

/- Actual radius plugin program; only framing reads its three copied input words. -/
noncomputable def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .setup l => mapS setupEmb setupLabel (ClosestShortSetup.prog l)
  | .inner l => mapS innerEmb innerLabel (ClosestShortInner.callableHost l)
  | .copy f => moveB (source f) .temp some id (.copy f) (.back f)
  | .back f => splitB .temp (source f) .payload some id id (.back f) (.emit f)
  | .emit f => emitFrame .payload .acc some id (.emit f) (after f)
  | .copyBudget => moveB budget .temp some id .copyBudget .backBudget
  | .backBudget => splitB .temp budget .acc some id id .backBudget .makePayload
  | .makePayload => moveB .acc .payload some id .makePayload .makeFrame
  | .makeFrame => emitFrame .payload .acc some id .makeFrame .pending
  | .pending => moveB .acc (.inner .pending) some id .pending .clearMask
  | .clearMask => cleanS [maskStack] .clearMask (.inner .next)
  | .exit _ => .halt

private lemma embeds_setup : Embeds setupEmb setupLabel ClosestShortSetup.prog prog := by
  intro l
  cases l with
  | done v => cases v <;> exact Or.inr rfl
  | _ => exact Or.inl rfl

private lemma embeds_inner : Embeds innerEmb innerLabel ClosestShortInner.callableHost prog := by
  intro l
  cases l with
  | emit v => exact Or.inr rfl
  | _ => exact Or.inl rfl

/- Inputs always retain their bit strings and unary radius; only the displayed work tapes vary. -/
def st (x y : List Bool) (d : ℕ) (m p a pending : List Bool) : K → List Bool
  | .setup k => ClosestShortSetup.initial x y d m k
  | .inner .pending => pending
  | .inner _ => []
  | .temp => []
  | .payload => p
  | .acc => a

/- Clean input and exit layout. -/
abbrev initial (x y : List Bool) (d : ℕ) : K → List Bool := st x y d [] [] [] []

variable (x y : List Bool) (d : ℕ) (m p a q : List Bool)

private lemma set_payload : update (st x y d m p a []) .payload q = st x y d m q a [] := by
  funext k
  cases k with | inner j => cases j <;> rfl | _ => rfl

private lemma set_acc : update (st x y d m p a []) .acc q = st x y d m p q [] := by
  funext k
  cases k with | inner j => cases j <;> rfl | _ => rfl

def fieldWord (f : Field) (x y m : List Bool) : List Bool :=
  match f with | .target => y | .mask => m | .candidate => x

private lemma framed (f : Field) (v : Bool) :
    RunLe prog (3 * (fieldWord f x y m).length + 3)
      ⟨some (.copy f), v, st x y d m [] a []⟩
      ⟨some (after f), false, st x y d m [] ((delimit (fieldWord f x y m)).reverse ++ a) []⟩ := by
  let w := fieldWord f x y m
  have h₁ := copy_run (M := prog) (a := source f) (b := K.payload) (t := K.temp)
    (first := .copy f) (second := .back f) (next := .emit f) rfl rfl
    (by cases f <;> decide) (by cases f <;> decide) (by decide) (st x y d m [] a []) v rfl
  have hsrc : st x y d m [] a [] (source f) = w := by cases f <;> rfl
  change RunLe prog (2 * (st x y d m [] a [] (source f)).length + 2) _
    ⟨some (.emit f), false, update (st x y d m [] a []) .payload
      (st x y d m [] a [] (source f) ++ [])⟩ at h₁
  rw [hsrc, List.append_nil, set_payload] at h₁
  have h₂ := StackFrames.emit_word (M := prog) (a := K.payload) (b := K.acc)
    (self := .emit f) (next := after f) rfl (by decide) (st x y d m w a []) false
  change RunLe prog (w.length + 1) _
    ⟨some (after f), false, update (update (st x y d m w a []) .payload []) .acc ((delimit
      w).reverse ++ a)⟩ at h₂
  rw [set_payload, set_acc] at h₂
  exact (h₁.trans h₂).mono (by change 2 * w.length + 2 + (w.length + 1) ≤ 3 * w.length + 3; omega)

private lemma append_budget :
    RunLe prog (2 * d + 2) ⟨some .copyBudget, false, st x y d m [] a []⟩
      ⟨some .makePayload, false, st x y d m [] (List.replicate d true ++ a) []⟩ := by
  have h := copy_run (M := prog) (a := budget) (b := K.acc) (t := K.temp)
    (first := .copyBudget) (second := .backBudget) (next := .makePayload) rfl rfl
    (by decide) (by decide) (by decide) (st x y d m [] a []) false rfl
  change RunLe prog (2 * (List.replicate d true).length + 2) _
    ⟨some .makePayload, false, update (st x y d m [] a []) .acc (List.replicate d true ++ a)⟩ at h
  rwa [List.length_replicate, set_acc] at h

private lemma make_payload :
    ∃ v', RunLe prog (a.length + 1) ⟨some .makePayload, false, st x y d m [] a []⟩
      ⟨some .makeFrame, v', st x y d m a.reverse [] []⟩ := by
  obtain ⟨v', h⟩ := move_run (M := prog) (a := K.acc) (b := K.payload)
    (self := .makePayload) (next := .makeFrame) rfl (by decide) (st x y d m [] a []) false
  change RunLe prog (a.length + 1) _
    ⟨some .makeFrame, v', update (update (st x y d m [] a []) .acc []) .payload (a.reverse ++
      [])⟩ at h
  rw [List.append_nil, set_acc, set_payload] at h
  exact ⟨v', h⟩

private lemma make_frame (v : Bool) :
    RunLe prog (p.length + 1) ⟨some .makeFrame, v, st x y d m p [] []⟩
      ⟨some .pending, false, st x y d m [] (delimit p).reverse []⟩ := by
  have h := StackFrames.emit_word (M := prog) (a := K.payload) (b := K.acc)
    (self := .makeFrame) (next := .pending) rfl (by decide) (st x y d m p [] []) v
  change RunLe prog (p.length + 1) _
    ⟨some .pending, false, update (update (st x y d m p [] []) .payload []) .acc ((delimit
      p).reverse ++ [])⟩ at h
  rwa [List.append_nil, set_payload, set_acc] at h

private lemma move_pending :
    ∃ v', RunLe prog (a.length + 1) ⟨some .pending, false, st x y d m [] a []⟩
      ⟨some .clearMask, v', st x y d m [] [] a.reverse⟩ := by
  obtain ⟨v', h⟩ := move_run (M := prog) (a := K.acc) (b := K.inner .pending)
    (self := .pending) (next := .clearMask) rfl (by decide) (st x y d m [] a []) false
  have he : update (st x y d m [] [] []) (.inner .pending) a.reverse = st x y d m [] [] a.reverse
    := by
    funext k
    cases k with | inner j => cases j <;> rfl | _ => rfl
  change RunLe prog (a.length + 1) _
    ⟨some .clearMask, v', update (update (st x y d m [] a []) .acc []) (.inner .pending)
      (a.reverse ++ [])⟩ at h
  rw [List.append_nil, set_acc, he] at h
  exact ⟨v', h⟩

private lemma clear_mask (v : Bool) :
    RunLe prog (m.length + 1) ⟨some .clearMask, v, st x y d m [] [] q⟩
      ⟨some (.inner .next), false, st x y d [] [] [] q⟩ := by
  have h := clear_run (M := prog) (a := maskStack) (self := .clearMask)
    (next := .inner .next) rfl (st x y d m [] [] q) v
  have he : update (st x y d m [] [] q) maskStack [] = st x y d [] [] [] q := by
    funext k
    cases k with
    | setup j => cases j with
      | near j => cases j <;> rfl
      | _ => rfl
    | inner j => cases j <;> rfl
    | _ => rfl
  exact he ▸ h

/- Exact inner node body before the outer worklist delimiter. -/
def rootBody (x y m : List Bool) (d : ℕ) : List Bool :=
  delimit y ++ delimit m ++ delimit x ++ List.replicate d true

/- Root preparation preserves the inputs and clears all workspace except for one framed root. -/
lemma root_run (v : Bool) :
    RunLe prog (12 * (x.length + y.length + m.length + d + 1) + 30)
      ⟨some (.copy .target), v, st x y d m [] [] []⟩
      ⟨some (.inner .next), false, st x y d [] [] [] (delimit (rootBody x y m d))⟩ := by
  let root := rootBody x y m d
  let ay := (delimit y).reverse
  let am := (delimit m).reverse ++ ay
  let ax := (delimit x).reverse ++ am
  let ar := List.replicate d true ++ ax
  have h₁ := framed x y d m [] .target v
  have h₂ := framed x y d m ay .mask false
  have h₃ := framed x y d m am .candidate false
  have h₄ := append_budget x y d m ax
  have hp : ar.reverse = root := by
    simp [ar, ax, am, ay, root, rootBody, List.reverse_append, List.append_assoc]
  obtain ⟨v₅, h₅⟩ := make_payload x y d m ar
  rw [hp] at h₅
  have h₆ := make_frame x y d m root v₅
  obtain ⟨v₇, h₇⟩ := move_pending x y d m (delimit root).reverse
  rw [List.reverse_reverse] at h₇
  have h₈ := clear_mask x y d m (delimit root) v₇
  simp only [fieldWord, after, List.append_nil] at h₁ h₂ h₃
  have wall := (((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans h₈)
  apply wall.mono
  simp only [List.length_reverse, length_delimit, root, rootBody, ar, ax, am, ay,
    List.length_append,
    List.length_replicate]
  omega

variable {n : ℕ}

/- The scanner invokes the plugin only on canonical permutations of a common alphabet. -/
def Domain (r s : List ℕ) (_d : ℕ) : Prop :=
  ∃ n : ℕ, r.Perm (List.range' 1 n) ∧ s.Perm (List.range' 1 n)

/- Encoded rows, physically present unary budget, and a unit for zero inputs. -/
def wireSize (r s : List ℕ) (d : ℕ) : ℕ := (bitEncode r).length + (bitEncode s).length + d + 1

/- Uniform per-visit polynomial envelope in a single input size. -/
def visitPoly (S : ℕ) : ℕ :=
  DepthFirst.visitTime (8 * S) (234 * S ^ 2 * (16 * S + 1)) (500 * S ^ 2)

/- Fixed polynomial including setup, framing, and host cleanup. The push bound is a
single constant of the fixed finite inner machine, independent of the input. -/
noncomputable def poly (S : ℕ) : ℕ :=
  32 * S ^ 2 + 60 * S +
    ((MetaMathlibExt.TM2Composition.pushBound ClosestShortInner.component.machine + 1) *
      (visitPoly S + 1) + (16 * S + 3))

/- The outer row scanner's input clock: a fixed polynomial times the inner visit cap. -/
noncomputable def cost (r s : List ℕ) (d : ℕ) : ℕ :=
  poly (wireSize r s d) *
    Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace.visitCap d

private lemma setup_run (p q : Perm (Fin n)) (d : ℕ) (v : Bool) :
    let X := bitEncode (permWord p)
    let Y := bitEncode (permWord q)
    let h := (disagreement p q).card ≤ 3 * d
    ∃ v', RunLe prog (ClosestShortSetup.time (X.length + Y.length) n d)
      ⟨some entry, v, initial X Y d⟩
      ⟨some (if h then .copy .target else .exit false), v',
        st X Y d (if h then ClosestShortSetup.neighborhoodWord d p q else []) [] [] []⟩ := by
  let X := bitEncode (permWord p)
  let Y := bitEncode (permWord q)
  let h := (disagreement p q).card ≤ 3 * d
  let m := if h then ClosestShortSetup.neighborhoodWord d p q else []
  obtain ⟨v', T, hr, hf, ha⟩ := ClosestShortSetup.run_permWord_embedded setupEmb setupLabel
    embeds_setup
    p q d [] v (initial X Y d) (by intro j; simp [initial, st, setupEmb, X, Y])
  have he : T = st X Y d m [] [] [] := by
    funext k
    cases k with
    | setup j => simpa [setupEmb, st, X, Y, m, h] using ha j
    | inner j => cases j <;> exact hf _ (fun _ hn => K.noConfusion hn)
    | _ => exact hf _ (fun _ hn => K.noConfusion hn)
  rw [he] at hr
  by_cases hb : (disagreement p q).card ≤ 3 * d
  · exact ⟨v', by simpa only [m, h, X, Y, setupLabel, hb, decide_true, ite_true] using hr⟩
  · exact ⟨v', by simpa only [m, h, X, Y, setupLabel, hb, decide_false, ite_false] using hr⟩

open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
  (visitCap visitCap_pos fanout radiusTest_correct within_legal_iff_source innerContext_length
    wireNode_length)

private lemma inner_call (p q : Perm (Fin n)) (d : ℕ) (hc : (disagreement p q).card ≤ 3 * d) :
    let X := bitEncode (permWord p)
    let Y := bitEncode (permWord q)
    let m := ClosestShortSetup.neighborhoodWord d p q
    let P := ClosestShortInner.payloadBound q m d
    let C := ClosestShortInner.childBound q m d (fanout d)
    let T := ClosestShortInner.localTime Y.length n d
    let R := DepthFirst.frames [ClosestShortInner.radiusRoot p q d]
    ∃ k, k ≤ visitCap d ∧ RunLe prog (ClosestShortInner.component.haltTime R.length P C T k)
      ⟨some (.inner .next), false, st X Y d [] [] [] (delimit (rootBody X Y m d))⟩
      ⟨some (.exit (radiusTest d p q)), false, initial X Y d⟩ := by
  let X := bitEncode (permWord p)
  let Y := bitEncode (permWord q)
  let m := ClosestShortSetup.neighborhoodWord d p q
  let S := st X Y d [] [] [] (delimit (rootBody X Y m d))
  obtain ⟨k, U, hk, hr, hf, ha⟩ := ClosestShortInner.run_radius_return_embedded
    innerEmb innerLabel embeds_inner p q d hc false S (by
      intro j
      cases j <;> simp [innerEmb, st, S, DepthFirst.ready, DepthFirst.hostStacks,
        ClosestShortInner.radiusRoot, rootBody, wireNode, innerContext, X, Y, m])
  have he : U = initial X Y d := by
    funext j
    cases j with
    | inner j => cases j <;> simpa [innerEmb, initial, st] using ha _
    | _ => exact hf _ (fun _ hn => K.noConfusion hn)
  exact ⟨k, hk, he ▸ hr⟩

private lemma degree_le (p : Perm (Fin n)) : n ≤ (bitEncode (permWord p)).length := by
  have h := decoded_list_length_le (bitDecode_bitEncode (permWord p))
  simpa only [Cslib.Complexity.PermutationConsensus.ClosestSearch.length_permWord] using h

private lemma padding (s : ℕ) {cap : ℕ} (hcap : 1 ≤ cap) : s ≤ s * cap := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left s hcap

/- A uniform bound for the inner host, independent of how early the DFS stops. -/
lemma inner_cost_le (p q : Perm (Fin n)) (d k : ℕ) (hk : k ≤ visitCap d) :
    let S := wireSize (permWord p) (permWord q) d
    let m := ClosestShortSetup.neighborhoodWord d p q
    let P := ClosestShortInner.payloadBound q m d
    let C := ClosestShortInner.childBound q m d (fanout d)
    let T := ClosestShortInner.localTime (bitEncode (permWord q)).length n d
    let R := DepthFirst.frames [ClosestShortInner.radiusRoot p q d]
    ClosestShortInner.component.haltTime R.length P C T k ≤
      ((MetaMathlibExt.TM2Composition.pushBound ClosestShortInner.component.machine + 1) *
        (visitPoly S + 1) + (16 * S + 3)) * visitCap d := by
  let X := bitEncode (permWord p)
  let Y := bitEncode (permWord q)
  let S := wireSize (permWord p) (permWord q) d
  let m := ClosestShortSetup.neighborhoodWord d p q
  let P := ClosestShortInner.payloadBound q m d
  let C := ClosestShortInner.childBound q m d (fanout d)
  let T := ClosestShortInner.localTime Y.length n d
  let R := DepthFirst.frames [ClosestShortInner.radiusRoot p q d]
  let V := visitCap d
  let A := MetaMathlibExt.TM2Composition.pushBound ClosestShortInner.component.machine + 1
  have hx : n ≤ X.length := degree_le p
  have hv : 1 ≤ V := visitCap_pos d
  have hS : S = X.length + Y.length + d + 1 := rfl
  have hs : 1 ≤ S := by rw [hS]; omega
  have hd : d ≤ S := by rw [hS]; omega
  have hm : m.length = n := by simp [m, ClosestShortSetup.neighborhoodWord]
  have hP : P ≤ 8 * S := by
    change ClosestShortInner.payloadBound q m d ≤ _
    rw [ClosestShortInner.payloadBound, innerContext_length, hm, hS]
    change 2 * Y.length + 2 * n + 2 + 2 * Y.length + 1 + d ≤ _
    omega
  have hR : R.length = 2 * P + 1 := by
    change (DepthFirst.frames [ClosestShortInner.radiusRoot p q d]).length = _
    simp only [DepthFirst.frames_cons, DepthFirst.frames_nil, List.append_nil,
      length_delimit, ClosestShortInner.radiusRoot, wireNode_length _ _ q]
    rfl
  have hfan : fanout d ≤ 234 * S ^ 2 := by
    have hd₂ := Nat.pow_le_pow_left hd 2
    have hss : S ≤ S ^ 2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left S hs
    have hd₁ : d ≤ S ^ 2 := hd.trans hss
    unfold fanout
    nlinarith
  have hC : C ≤ 234 * S ^ 2 * (16 * S + 1) := by
    change fanout d * (2 * P + 1) ≤ _
    exact Nat.mul_le_mul hfan (by omega)
  have hT : T ≤ 500 * S ^ 2 := by
    exact (ClosestShortInner.localTime_le _ _ _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by rw [hS]; omega) _))
  have hvisit : DepthFirst.visitTime P C T ≤ visitPoly S := by
    unfold visitPoly DepthFirst.visitTime
    omega
  have hstep : k * DepthFirst.visitTime P C T + 1 ≤ V * (visitPoly S + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hh := Nat.mul_le_mul (show k ≤ V from hk) hvisit
    omega
  change ClosestShortInner.component.haltTime R.length P C T k ≤ (A * (visitPoly S + 1) +
    (16 * S + 3)) * V
  calc
    _ = A * (k * DepthFirst.visitTime P C T + 1) + (R.length + 2) := by
      unfold DepthFirst.Component.haltTime A
      ring
    _ ≤ A * (V * (visitPoly S + 1)) + (16 * S + 3) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hstep) (by omega)
    _ ≤ A * (V * (visitPoly S + 1)) + (16 * S + 3) * V :=
      Nat.add_le_add_left (padding _ hv) _
    _ = _ := by ring

private lemma setup_cost_le (p q : Perm (Fin n)) (d : ℕ) :
    ClosestShortSetup.time ((bitEncode (permWord p)).length + (bitEncode (permWord q)).length) n d ≤
      32 * (wireSize (permWord p) (permWord q) d) ^ 2 := by
  have h := ClosestShortSetup.time_permWord_le p q d
  refine h.trans ?_
  unfold wireSize
  rw [pow_two, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

private lemma root_cost_le (p q : Perm (Fin n)) (d : ℕ) :
    12 * ((bitEncode (permWord p)).length + (bitEncode (permWord q)).length +
      (ClosestShortSetup.neighborhoodWord d p q).length + d + 1) + 30 ≤
      60 * wireSize (permWord p) (permWord q) d := by
  have h := degree_le p
  simp only [wireSize, ClosestShortSetup.neighborhoodWord, List.length_ofFn]
  omega

/- The exact typed radius computation by the complete, callable plugin program. -/
theorem run_permWord (p q : Perm (Fin n)) (d : ℕ) :
    let X := bitEncode (permWord p)
    let Y := bitEncode (permWord q)
    ∃ v, RunLe prog (cost (permWord p) (permWord q) d)
      ⟨some entry, false, initial X Y d⟩
      ⟨some (.exit (radiusTest d p q)), v, initial X Y d⟩ := by
  let X := bitEncode (permWord p)
  let Y := bitEncode (permWord q)
  let m := ClosestShortSetup.neighborhoodWord d p q
  let S := wireSize (permWord p) (permWord q) d
  let V := visitCap d
  have hv : 1 ≤ V := visitCap_pos d
  obtain ⟨v, h⟩ := setup_run p q d false
  by_cases hc : (disagreement p q).card ≤ 3 * d
  · simp only [hc, ite_true] at h
    have hroot := root_run X Y d m v
    obtain ⟨k, hk, hr⟩ := inner_call p q d hc
    refine ⟨false, ((h.trans hroot).trans hr).mono ?_⟩
    have h₁ := setup_cost_le p q d
    have h₂ := root_cost_le p q d
    have h₃ := inner_cost_le p q d k hk
    have h₄ := padding (32 * S^2 + 60 * S) hv
    change _ ≤ poly S * V
    rw [poly, Nat.add_mul]
    exact Nat.add_le_add ((Nat.add_le_add h₁ h₂).trans h₄) h₃
  · simp only [hc, ite_false] at h
    have hfalse : radiusTest d p q = false := by
      simp [Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace.radiusTest,
        Nat.lt_of_not_ge hc]
    refine ⟨v, ?_⟩
    rw [hfalse]
    apply h.mono
    have h₁ := setup_cost_le p q d
    apply h₁.trans
    change 32 * S ^ 2 ≤ poly S * V
    exact (show 32 * S^2 ≤ poly S by unfold poly; omega).trans (padding _ hv)

/- The complete setup/DFS agrees with the original list specification on permutation words. -/
lemma radius_eq_source (p q : Perm (Fin n)) (d : ℕ) :
    radiusTest d p q = PermutationConsensus.within (.moves .shortBlock) (permWord p) (permWord q)
      d :=
  Bool.eq_iff_iff.mpr ((radiusTest_correct d p q).trans (within_legal_iff_source p q d))

/- The actual machine's layout is the scanner's public call convention. -/
lemma initial_eq_callStacks (x y : List Bool) (d : ℕ) :
    initial x y d = ClosestOuterRowScan.callStacks candidate tested budget x y d := by
  funext k
  cases k with
  | inner k => cases k <;> rfl
  | setup k =>
    cases k with
    | pos k => cases k with
      | source s | scan s | bits s => cases s <;> rfl
      | _ => rfl
    | near k => cases k <;> rfl
    | _ => rfl
  | _ => rfl

/- Callable plugin for the actual timed outer row scanner. Its pure result is exactly the pinned
short-block metric on the original canonical rows, and both exits restore the call layout. -/
noncomputable def inner : ClosestOuterRowScan.Inner K Lab where
  candidate := candidate
  tested := tested
  budget := budget
  xy := by decide
  xd := by decide
  yd := by decide
  entry := entry
  exit := .exit
  initial := false
  exit_injective := fun _ _ h => Lab.exit.inj h
  prog := prog
  halt_exit := fun _ => rfl
  Domain := Domain
  radius := PermutationConsensus.within (.moves .shortBlock)
  cost := cost
  runs := by
    intro r s d h
    obtain ⟨n, hr, hs⟩ := h
    obtain ⟨p, rfl⟩ := PermutationConsensus.ClosestSearch.exists_permWord hr
    obtain ⟨q, rfl⟩ := PermutationConsensus.ClosestSearch.exists_permWord hs
    rw [← initial_eq_callStacks, ← radius_eq_source p q d]
    exact run_permWord p q d

/- The radius clock is monotone in the single wire-size envelope. -/
lemma poly_mono : Monotone poly := by
  intro s t h
  unfold poly visitPoly DepthFirst.visitTime
  gcongr

/- Input-independent coefficient for the cubic form of the per-visit polynomial. -/
noncomputable def cubicCoeff : ℕ :=
  (MetaMathlibExt.TM2Composition.pushBound ClosestShortInner.component.machine + 1) * 8500 + 111

/- A monomial form suitable for absorbing the binary-encoded parameter. -/
lemma poly_le_cubic (S : ℕ) (hs : 1 ≤ S) : poly S ≤ cubicCoeff * S ^ 3 := by
  let A := MetaMathlibExt.TM2Composition.pushBound ClosestShortInner.component.machine + 1
  have h₀ : 1 ≤ S ^ 3 := Nat.pow_pos (by omega)
  have h₁ : S ≤ S ^ 3 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < S) (by decide : 1 ≤ 3))
  have h₂ : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hv : visitPoly S + 1 ≤ 8500 * S ^ 3 := by
    have he : visitPoly S + 1 = 7488 * S^3 + 968 * S^2 + 16 * S + 7 := by
      unfold visitPoly DepthFirst.visitTime
      ring
    rw [he]
    omega
  calc
    poly S ≤ 32 * S^2 + 60 * S + (A * (8500 * S^3) + (16 * S + 3)) := by
      unfold poly A
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _) _
    _ = A * (8500 * S^3) + (32 * S^2 + 76 * S + 3) := by ring
    _ ≤ A * (8500 * S^3) + 111 * S^3 := Nat.add_le_add_left (by omega) _
    _ = _ := by unfold cubicCoeff A; ring

lemma cost_le_cubic (r s : List ℕ) (d : ℕ) :
    cost r s d ≤ cubicCoeff * (wireSize r s d) ^ 3 * visitCap d :=
  Nat.mul_le_mul_right _ (poly_le_cubic _ (by unfold wireSize; omega))

end Cslib.Complexity.ClosestShortRadius
