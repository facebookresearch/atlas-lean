/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.Host
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Bounded depth-first search on a framed TM2 worklist

The local component classifies an arbitrary bit-list payload as a success, a skipped node,
or a node with a list of successors. The host decodes only the first pending node and
prepends only the emitted successor frames. A finite derivation for the pure pending-list
semantics supplies a bounded run of the host; there is no assumption that search always
terminates, nor that the local component works on nodes outside the derivation.
-/

@[expose] public section

namespace Cslib.Complexity.DepthFirst

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding

/- Frame each pending payload, in the order in which the nodes are to be visited. -/
def frames (xs : List (List Bool)) : List Bool := xs.flatMap delimit

@[simp] theorem frames_nil : frames [] = [] := rfl

@[simp] theorem frames_cons (x : List Bool) (xs : List (List Bool)) :
    frames (x :: xs) = delimit x ++ frames xs := rfl

@[simp] theorem frames_append (xs ys : List (List Bool)) :
    frames (xs ++ ys) = frames xs ++ frames ys := List.flatMap_append

/- What the local classifier reports for a node. -/
inductive Outcome
  | yes
  | skip
  | children (xs : List (List Bool))

/- Number of framed bits to prepend, zero on a non-expansion. -/
def Outcome.frameLength : Outcome → ℕ
  | .yes | .skip => 0
  | .children xs => (frames xs).length

/- A finite worklist derivation, with a count of node visits and explicit bounds on the
payload read and the successor frames emitted at each visit. Only the visited nodes must
satisfy the relation. Prepending successors gives depth-first, left-to-right order. -/
inductive Visits (visit : List Bool → Outcome → Prop) (payloadBound childBound : ℕ) :
    List (List Bool) → Bool → ℕ → Prop
  | empty : Visits visit payloadBound childBound [] false 0
  | yes {x xs} : visit x .yes → x.length ≤ payloadBound →
      Visits visit payloadBound childBound (x :: xs) true 1
  | skip {x xs answer n} : visit x .skip → x.length ≤ payloadBound →
      Visits visit payloadBound childBound xs answer n →
      Visits visit payloadBound childBound (x :: xs) answer (n + 1)
  | children {x xs children answer n} : visit x (.children children) → x.length ≤ payloadBound →
      (frames children).length ≤ childBound →
      Visits visit payloadBound childBound (children ++ xs) answer n →
      Visits visit payloadBound childBound (x :: xs) answer (n + 1)

/- The local program and its entry, exit, input and successor-output locations. The input
and successor-output stacks may be the same; the three exit labels must be distinct. -/
structure Component (K L : Type) where
  /- Local homogeneous Bool-stack program. -/
  prog : L → TM2.Stmt (fun _ : K => Bool) L Bool
  /- Stack receiving the raw node payload. -/
  input : K
  /- Stack holding the concatenation of successor frames. -/
  output : K
  /- Label at which to start classifying a node. -/
  start : L
  /- Successful leaf. -/
  yes : L
  /- Failed leaf. -/
  skip : L
  /- An expansion, with output on `output`. -/
  children : L
  /- Success and skip are distinct. -/
  yes_ne_skip : yes ≠ skip
  /- Success and expansion are distinct. -/
  yes_ne_children : yes ≠ children
  /- Skip and expansion are distinct. -/
  skip_ne_children : skip ≠ children
  /- At the success label the local program halts. -/
  halt_yes : prog yes = .halt
  /- At the skip label the local program halts. -/
  halt_skip : prog skip = .halt
  /- At the expansion label the local program halts. -/
  halt_children : prog children = .halt
  /- An enumeration of the local stacks, used for final cleanup. -/
  ks : List K
  /- Each local stack occurs at most once. -/
  ks_nodup : ks.Nodup
  /- Every local stack occurs in the enumeration. -/
  mem_ks : ∀ k, k ∈ ks

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/- The local exit label for the given semantic outcome. -/
def Component.exit (c : Component K L) : Outcome → L
  | .yes => c.yes
  | .skip => c.skip
  | .children _ => c.children

/- The component reaches its exact exit configuration within `time`. A skip clears all
local stacks; an expansion clears all but its framed output, which the host consumes.
Success need not clear any stacks because the component is not called again. -/
def Component.LocalRun (c : Component K L) (time : ℕ) (x : List Bool) (o : Outcome) : Prop :=
  ∃ v S, RunLe c.prog time
    ⟨some c.start, false, update (fun _ => []) c.input x⟩ ⟨some (c.exit o), v, S⟩ ∧
    match o with
    | .yes => True
    | .skip => S = fun _ => []
    | .children xs => S = update (fun _ => []) c.output (frames xs)

/- The host's pending, temporary and answer stacks, disjoint from the local stacks. -/
inductive Stack (K : Type)
  | pending | scratch | output | comp (k : K)
  deriving DecidableEq, Fintype

/- Host phase labels and a copy of the local component's internal labels. -/
inductive Label (L : Type)
  | next | read | transfer | start | reverseChildren | prependChildren
  | answer (b : Bool) | emit (b : Bool) | comp (l : L)
  deriving DecidableEq, Fintype

/- Stack contents during the loop, before the answer is emitted. -/
def hostStacks (pending scratch : List Bool) (localStacks : K → List Bool) : Stack K → List Bool
  | .pending => pending
  | .scratch => scratch
  | .output => []
  | .comp k => localStacks k

/- The only populated stack between visits is the framed pending worklist. -/
def ready (xs : List (List Bool)) (v : Bool) :
    TM2.Cfg (fun _ : Stack K => Bool) (Label L) Bool :=
  ⟨some .next, v, hostStacks (frames xs) [] (fun _ => [])⟩

/- Embed the component on its own private stacks. -/
def embedding (K : Type) : SEmb (fun _ : K => Bool) (fun _ : Stack K => Bool) where
  e := .comp
  inj _ _ h := Stack.comp.inj h
  ι _ := Equiv.refl Bool

/- Relabel the three local exits as host continuations. -/
def Component.relabel (c : Component K L) (l : L) : Label L :=
  if l = c.yes then .answer true
  else if l = c.skip then .next
  else if l = c.children then .reverseChildren
  else .comp l

omit [DecidableEq K] in
private theorem relabel_yes (c : Component K L) : c.relabel c.yes = .answer true := by
  simp [Component.relabel]

omit [DecidableEq K] in
private theorem relabel_skip (c : Component K L) : c.relabel c.skip = .next := by
  simp [Component.relabel, c.yes_ne_skip.symm]

omit [DecidableEq K] in
private theorem relabel_children (c : Component K L) :
    c.relabel c.children = .reverseChildren := by
  simp [Component.relabel, c.yes_ne_children.symm, c.skip_ne_children.symm]

/- All non-answer stacks, for the final cleanup only. -/
def Component.cleanupStacks (c : Component K L) : List (Stack K) :=
  .pending :: .scratch :: c.ks.map .comp

omit [DecidableEq K] [DecidableEq L] in
private theorem cleanupStacks_nodup (c : Component K L) : c.cleanupStacks.Nodup := by
  have h := c.ks_nodup.map fun _ _ h => Stack.comp.inj h
  simp [Component.cleanupStacks, h]

omit [DecidableEq K] [DecidableEq L] in
private theorem mem_cleanupStacks (c : Component K L) (k : Stack K) :
    k ∈ c.cleanupStacks ↔ k ≠ .output := by
  cases k <;> simp [Component.cleanupStacks, c.mem_ks]

/- Decode the next frame, run the component, and put its children before the old pending
suffix. The answer phase discards remaining work and halts with exactly one output bit. -/
def Component.host (c : Component K L) : Label L → TM2.Stmt (fun _ : Stack K => Bool) (Label L) Bool
  | .next => .peek .pending (fun _ o => o.isSome)
      (.branch id (.goto fun _ => .read) (.goto fun _ => .answer false))
  | .read => FramedCNF.Block.read .pending .scratch some id .read .transfer (.answer false)
  | .transfer => moveB .scratch (.comp c.input) some id .transfer .start
  | .start => .load (fun _ => false) (.goto fun _ => c.relabel c.start)
  | .reverseChildren => moveB (.comp c.output) .scratch some id .reverseChildren .prependChildren
  | .prependChildren => moveB .scratch .pending some id .prependChildren .next
  | .answer b => cleanS c.cleanupStacks (.answer b) (.emit b)
  | .emit b => .load (fun _ => false) (.push .output (fun _ => b) .halt)
  | .comp l => mapS (embedding K) c.relabel (c.prog l)

omit [DecidableEq K] in
/- Embedded local steps preserve all host-only stacks. -/
theorem Component.embeds_host (c : Component K L) :
    Embeds (embedding K) c.relabel c.prog c.host := by
  intro l
  by_cases hy : l = c.yes
  · exact .inr (hy ▸ c.halt_yes)
  by_cases hs : l = c.skip
  · exact .inr (hs ▸ c.halt_skip)
  by_cases hc : l = c.children
  · exact .inr (hc ▸ c.halt_children)
  left
  simp only [Component.relabel, hy, hs, hc, ite_false]
  rfl

omit [DecidableEq K] in
private theorem agree_stacks (p s : List Bool) (S : K → List Bool) :
    Agree (embedding K) S (hostStacks p s S) := by
  intro k
  simp [embedding, hostStacks]

omit [DecidableEq K] in
private theorem stacks_of_agree_frame {p s : List Bool} {S U : K → List Bool}
    {T : Stack K → List Bool} (ha : Agree (embedding K) U T)
    (hf : Frame (embedding K) (hostStacks p s S) T) : T = hostStacks p s U := by
  funext k
  cases k with
  | pending => exact hf _ (fun _ h => nomatch h)
  | scratch => exact hf _ (fun _ h => nomatch h)
  | output => exact hf _ (fun _ h => nomatch h)
  | comp k => simpa [embedding, hostStacks] using ha k

/- Read just the top node, in `2 * x.length + 4` steps, preserving the pending suffix. -/
theorem Component.read_run (c : Component K L) (x : List Bool) (xs : List (List Bool)) (v : Bool) :
    Run c.host (2 * x.length + 4) (ready (x :: xs) v)
      ⟨some (c.relabel c.start), false,
        hostStacks (frames xs) [] (update (fun _ => []) c.input x)⟩ := by
  let S := hostStacks (K := K) (delimit x ++ frames xs) [] (fun _ => [])
  have r₁ : Run c.host 1 (ready (x :: xs) v) ⟨some .read, true, S⟩ := by
    apply Run.single
    cases x <;> rfl
  obtain ⟨T, r₂, hp, hs, hk⟩ := FramedCNF.Block.run_delimit
    (M := c.host) (a := .pending) (b := .scratch) (d := some) (g := id)
    (self := .read) (good := .transfer) (bad := .answer false) rfl (by simp) id
    (fun _ => rfl) x (frames xs) true S (by simp [S, hostStacks])
  have hT : T = hostStacks (frames xs) x.reverse (fun _ => []) := by
    funext k
    cases k with
    | pending => exact hp
    | scratch => simpa [S, hostStacks] using hs
    | output => exact hk _ (by simp) (by simp)
    | comp k => exact hk _ (by simp) (by simp)
  rw [hT] at r₂
  obtain ⟨w, U, r₃, hUs, hUi, hUk⟩ := moveB_run
    (M := c.host) (a := .scratch) (b := .comp c.input) (d := some) (g := id)
    (self := .transfer) (next := .start) rfl (by simp) x.reverse x.reverse [] false
    (hostStacks (frames xs) x.reverse (fun _ => [])) (by simp [hostStacks]) rfl rfl
  have hU : U = hostStacks (frames xs) [] (update (fun _ => []) c.input x) := by
    funext k
    cases k with
    | pending => exact hUk _ (by simp) (by simp)
    | scratch => exact hUs
    | output => exact hUk _ (by simp) (by simp)
    | comp k =>
      by_cases h : k = c.input
      · subst k
        simpa [hostStacks] using hUi
      · rw [hUk _ (by simp) (by simpa using h)]
        simp [hostStacks, h]
  rw [hU] at r₃
  have r₄ : Run c.host 1
      ⟨some .start, w, hostStacks (frames xs) [] (update (fun _ => []) c.input x)⟩
      ⟨some (c.relabel c.start), false,
        hostStacks (frames xs) [] (update (fun _ => []) c.input x)⟩ := Run.single rfl
  exact (((r₁.trans r₂).trans r₃).trans r₄).of_eq (by simp; omega)

/- Transfer successor frames in their original order, without moving the old pending suffix. -/
theorem Component.prepend_run (c : Component K L) (children xs : List (List Bool)) (v : Bool) :
    ∃ v', Run c.host (2 * (frames children).length + 2)
      ⟨some .reverseChildren, v,
        hostStacks (frames xs) [] (update (fun _ => []) c.output (frames children))⟩
      (ready (children ++ xs) v') := by
  let S := hostStacks (frames xs) [] (update (fun _ => []) c.output (frames children))
  obtain ⟨w, T, hr, ho, hs, hp, hk⟩ := Host.move2_run
    (M := c.host) (a := .comp c.output) (t := .scratch) (b := .pending)
    (d := some) (gt := id) (dt := some) (g := id)
    (l₁ := .reverseChildren) (l₂ := .prependChildren) (l₃ := .next)
    rfl rfl (by simp) (by simp) (by simp) (fun _ => rfl) (frames children) (frames children)
    [] v S (by simp [S, hostStacks]) rfl rfl rfl
  refine ⟨w, ?_⟩
  have hT : T = hostStacks (frames (children ++ xs)) [] (fun _ => []) := by
    funext k
    cases k with
    | pending => simpa [S, hostStacks] using hp
    | scratch => exact hs
    | output => exact hk _ (by simp) (by simp) (by simp)
    | comp k =>
      by_cases h : k = c.output
      · subst k
        exact ho
      · rw [hk _ (by simpa using h) (by simp) (by simp)]
        simp [S, hostStacks, h]
  rw [hT] at hr
  exact hr

private theorem Component.local_host_run (c : Component K L) {time : ℕ} {x : List Bool}
    {o : Outcome} (h : c.LocalRun time x o) (tail : List Bool) :
    ∃ v S, RunLe c.host time
      ⟨some (c.relabel c.start), false, hostStacks tail [] (update (fun _ => []) c.input x)⟩
      ⟨some (c.relabel (c.exit o)), v, hostStacks tail [] S⟩ ∧
      match o with
      | .yes => True
      | .skip => S = fun _ => []
      | .children xs => S = update (fun _ => []) c.output (frames xs) := by
  obtain ⟨v, S, hr, hS⟩ := h
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed c.relabel c.embeds_host hr (agree_stacks tail [] _)
  rw [stacks_of_agree_frame ha hf] at ht
  refine ⟨v, S, ht, ?_⟩
  cases o <;> exact hS

/- Uniform budget for one visit, including framing and successor insertion. -/
def visitTime (payloadBound childBound localTime : ℕ) : ℕ :=
  2 * payloadBound + 2 * childBound + localTime + 6

/- A finite derivation with `n` visits reaches the answer label within
`n * visitTime payloadBound childBound localTime + 1` steps. This bound does not
charge for the length of the old pending suffix, including on early success. -/
theorem Component.runLe_answer (c : Component K L) {visit : List Bool → Outcome → Prop}
    {payloadBound childBound localTime : ℕ}
    (hLocal : ∀ {x o}, visit x o → x.length ≤ payloadBound → o.frameLength ≤ childBound →
      c.LocalRun localTime x o)
    {xs : List (List Bool)} {answer : Bool} {n : ℕ}
    (h : Visits visit payloadBound childBound xs answer n) (v : Bool) :
    ∃ w fr S, RunLe c.host (n * visitTime payloadBound childBound localTime + 1) (ready xs v)
      ⟨some (.answer answer), w, hostStacks fr [] S⟩ := by
  induction h generalizing v with
  | empty =>
    refine ⟨false, [], fun _ => [], (Run.single ?_).le (by simp)⟩
    rfl
  | @yes x xs hx hSize =>
    obtain ⟨w, S, r, -⟩ := c.local_host_run (hLocal hx hSize (Nat.zero_le _)) (frames xs)
    rw [Component.exit, relabel_yes] at r
    exact ⟨w, frames xs, S, (((c.read_run x xs v).le le_rfl).trans r).mono (by
      simp [visitTime]; omega)⟩
  | @skip x xs answer n hx hSize _ ih =>
    obtain ⟨u, S, r, hS⟩ := c.local_host_run (hLocal hx hSize (Nat.zero_le _)) (frames xs)
    change S = (fun _ => []) at hS
    rw [Component.exit, relabel_skip, hS] at r
    obtain ⟨w, fr, F, hf⟩ := ih u
    exact ⟨w, fr, F, ((((c.read_run x xs v).le le_rfl).trans r).trans hf).mono (by
      simp only [Nat.add_mul, Nat.one_mul, visitTime]; omega)⟩
  | @children x xs children answer n hx hSize hChildren _ ih =>
    obtain ⟨u, S, r, hS⟩ := c.local_host_run (hLocal hx hSize hChildren) (frames xs)
    change S = update (fun _ => []) c.output (frames children) at hS
    rw [Component.exit, relabel_children, hS] at r
    obtain ⟨v', hp⟩ := c.prepend_run children xs u
    obtain ⟨w, fr, F, hf⟩ := ih v'
    have hVisit := (((c.read_run x xs v).le le_rfl).trans r).trans (hp.le le_rfl)
    exact ⟨w, fr, F, (hVisit.trans hf).mono (by
      simp only [Nat.add_mul, Nat.one_mul, visitTime]; omega)⟩

variable [Fintype K] [Fintype L]

/- The finite search machine, initialized with a framed worklist on the pending stack. -/
def Component.machine (c : Component K L) : FinTM2 where
  K := Stack K
  k₀ := .pending
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Label L
  main := .next
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := c.host

private theorem Component.initList_eq (c : Component K L) (xs : List (List Bool)) :
    initList c.machine (frames xs) = (ready xs false : c.machine.Cfg) := by
  erw [Host.initList_eq]
  change (⟨some .next, false, update (fun _ => []) .pending (frames xs)⟩ : c.machine.Cfg) = _
  unfold ready
  congr 1
  change update (fun _ : Stack K => ([] : List Bool)) .pending (frames xs) =
    hostStacks (frames xs) [] (fun _ => [])
  funext k
  cases k <;> simp [hostStacks]

/- Time to reach the answer, clean the stacks, and emit the answer bit. The push bound is a
constant of the finite machine. The initial pending length is charged only in final cleanup. -/
noncomputable def Component.haltTime (c : Component K L)
    (initialLength payloadBound childBound localTime n : ℕ) : ℕ :=
  let steps := n * visitTime payloadBound childBound localTime + 1
  steps + (initialLength + MetaMathlibExt.TM2Composition.pushBound c.machine * steps) + 2

/- A finite pure derivation yields an actual bounded halting run with one output bit
and all other stacks empty. The cost is linear in the number of visits, with linear
per-visit dependence on the payload, successor-frame, and local time bounds. -/
theorem Component.runLe_halt (c : Component K L) {visit : List Bool → Outcome → Prop}
    {payloadBound childBound localTime : ℕ}
    (hLocal : ∀ {x o}, visit x o → x.length ≤ payloadBound → o.frameLength ≤ childBound →
      c.LocalRun localTime x o)
    {xs : List (List Bool)} {answer : Bool} {n : ℕ}
    (h : Visits visit payloadBound childBound xs answer n) :
    RunLe c.machine.m (c.haltTime (frames xs).length payloadBound childBound localTime n)
      (initList c.machine (frames xs)) (haltList c.machine [answer]) := by
  let steps := n * visitTime payloadBound childBound localTime + 1
  let size := (frames xs).length + MetaMathlibExt.TM2Composition.pushBound c.machine * steps
  obtain ⟨v, fr, S, ⟨t, ht, run⟩⟩ := c.runLe_answer hLocal h false
  have hlen := Host.stk_length_le c.machine (N := (frames xs).length)
    (l := .next) (l' := .answer answer) (S := (ready xs false : c.machine.Cfg).stk)
    (fun k => by
      rw [← c.initList_eq xs]
      exact MetaMathlibExt.TM2Composition.initList_stk_length_le c.machine (frames xs) k) run
  let T := hostStacks fr [] S
  have hT (k : Stack K) : (T k).length ≤ size :=
    (hlen k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
  have rClean := clean_run (M := c.host) (self := .answer answer) (next := .emit answer)
    rfl (cleanupStacks_nodup c) size v T (fun k _ => hT k)
  have hClean : (fun k => if k ∈ c.cleanupStacks then [] else T k) = fun _ => [] := by
    funext k
    by_cases hk : k = .output
    · subst k
      simp [mem_cleanupStacks, T, hostStacks]
    · simp [mem_cleanupStacks, hk]
  rw [hClean] at rClean
  have rEmit : Run c.host 1 ⟨some (.emit answer), false, fun _ => []⟩
      (haltList c.machine [answer]) := by
    rw [Host.haltList_eq]
    exact Run.single rfl
  rw [c.initList_eq]
  exact (((run.le ht).trans rClean).trans (rEmit.le le_rfl)).mono (by
    change steps + (size + 1) + 1 ≤ steps + size + 2
    omega)

end Cslib.Complexity.DepthFirst
