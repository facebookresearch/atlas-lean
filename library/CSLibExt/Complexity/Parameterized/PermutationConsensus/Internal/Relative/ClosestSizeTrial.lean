/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyEnum
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeLoop
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2Callable

@[expose] public section

/-! # A shared-tape size trial for lazy pattern enumeration -/

namespace Cslib.Complexity.ClosestSizeTrial

open Cslib.Complexity.Internal
open _root_.Turing Function Computability MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PermutationConsensus.ClosestSearch ClosestValidityTools

set_option autoImplicit false

/- The empty size-`k` assignment, with exactly `k` units of fuel. -/
def rootNode (k : ℕ) : PatternNode k k := (k, fun _ => none)

/- The singleton framed node consumed by the actual enumerator host. -/
def rootWord (ctx : List Bool) (k : ℕ) : List Bool :=
  DepthFirst.frames [ClosestLazyEnum.wire ctx (rootNode k)]

/- All `k` slots of the initial assignment are unassigned. -/
theorem root_valid (k : ℕ) : ClosestLazyEnum.Valid (rootNode k) := by
  simp [ClosestLazyEnum.Valid, rootNode, freeSlots]

/- The clean three-input layout used by both the root constructor and the calling size loop. -/
def inputs {J : Type} [DecidableEq J] (context binary unary : J) (ctx : List Bool)
    (k : ℕ) : J → List Bool :=
  fun j => if j = context then ctx else if j = binary then encodeNat k
    else if j = unary then cnt true k else []

/- A finite root constructor with a real bounded run and a single redirectable exit. The
semantic leaf context is interpreted only by the leaf, not by this join. -/
structure RootPrep (J A : Type) [DecidableEq J] where
  /- Preserved shared context. -/
  context : J
  /- Preserved binary size. -/
  binary : J
  /- Preserved unary size. -/
  unary : J
  /- Output tape, subsequently borrowed as the DFS pending tape. -/
  root : J
  /- Distinct input ports. -/
  cb : context ≠ binary
  /- Distinct input ports. -/
  cu : context ≠ unary
  /- Distinct input ports. -/
  bu : binary ≠ unary
  /- The output tape is not a preserved input. -/
  rc : root ≠ context
  /- The output tape is not a preserved input. -/
  rb : root ≠ binary
  /- The output tape is not a preserved input. -/
  ru : root ≠ unary
  /- Entry label. -/
  entry : A
  /- Return label. -/
  exit : A
  /- Initial local bit. -/
  initial : Bool
  /- The actual root-construction program. -/
  prog : A → TM2.Stmt (fun _ : J => Bool) A Bool
  /- The return label may be redirected. -/
  halt_exit : prog exit = .halt
  /- Inputs on which the root constructor is verified. -/
  domain : List Bool → ℕ → Prop
  /- The leaf context for these shared inputs. -/
  leafCtx : List Bool → ℕ → List Bool
  /- The charged root construction clock. -/
  cost : List Bool → ℕ → ℕ
  /- The constructor preserves all inputs, returns the exact root, and clears scratch. -/
  runs : ∀ ctx k, domain ctx k → ∃ v,
    RunLe prog (cost ctx k) ⟨some entry, initial, inputs context binary unary ctx k⟩
      ⟨some exit, v, update (inputs context binary unary ctx k) root (rootWord (leafCtx ctx k) k)⟩

/- All prep tapes remain visible; the DFS pending tape aliases the prep output. -/
inductive K (J H : Type) | prep (j : J) | dfs (h : H)
  deriving DecidableEq, Fintype

/- The two phase controls plus the bit consumer and the fixed return labels. -/
inductive Lab (A B : Type) | prep (a : A) | dfs (b : B) | begin | read | clear (b : Bool)
  | done (b : Bool)
  deriving DecidableEq, Fintype

variable {J A I B : Type} [DecidableEq J] [DecidableEq I]
variable (R : RootPrep J A) (P : ClosestLazyEnum.CompleteLeaf I B)

/- The DFS tape type of the actual finite lazy enumerator. -/
abbrev DfsK (I : Type) := DepthFirst.Stack (ClosestLazyEnum.K I)
/- The live return wrapper's label type. -/
abbrev DfsLab (B : Type) := Option (DepthFirst.Label (ClosestLazyEnum.Lab B))

def prepEmb : SEmb (fun _ : J => Bool) (fun _ : K J (DfsK I) => Bool) :=
  ⟨K.prep, fun _ _ h => K.prep.inj h, fun _ => .refl _⟩

def dfsKey : DfsK I → K J (DfsK I)
  | .pending => .prep R.root
  | h => .dfs h

def dfsEmb : SEmb (fun _ : DfsK I => Bool) (fun _ : K J (DfsK I) => Bool) :=
  ⟨dfsKey R, by intro a b h; cases a <;> cases b <;> simp_all [dfsKey], fun _ => .refl _⟩

/- Physical prepared-root entry of the returning DFS host. -/
abbrev dfsStart : DfsLab B := some .next

def dfsLabel : DfsLab B → Lab A (DfsLab B)
  | none => .read
  | some l => .dfs (some l)

variable [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype B]

def prepLabel (l : A) : Lab A (DfsLab B) := if l = R.exit then .begin else .prep l

/- Dispatch to the prepared-root host, then turn its exact singleton output into an exit label. -/
noncomputable def prog : Lab A (DfsLab B) → TM2.Stmt (fun _ : K J (DfsK I) => Bool)
    (Lab A (DfsLab B)) Bool
  | .prep l => mapS prepEmb (prepLabel R) (R.prog l)
  | .begin => .load (fun _ => false) (.goto fun _ => .dfs dfsStart)
  | .dfs l => mapS (dfsEmb R) dfsLabel (ClosestLazyEnum.callable P l)
  | .read => .pop (.dfs .output) (fun _ b => b.getD false) (.goto .clear)
  | .clear b => .load (fun _ => false) (.goto fun _ => .done b)
  | .done _ => .halt

/- This is directly usable as the checked size loop's trial program. -/
noncomputable def trial : ClosestSizeLoop.Trial (K J (DfsK I)) (Lab A (DfsLab B)) where
  context := .prep R.context
  binary := .prep R.binary
  unary := .prep R.unary
  cb := fun h => R.cb (K.prep.inj h)
  cu := fun h => R.cu (K.prep.inj h)
  bu := fun h => R.bu (K.prep.inj h)
  entry := prepLabel R R.entry
  initial := R.initial
  exit := .done
  exits := by simp
  prog := prog R P
  halt_exit _ := rfl

private theorem embeds_prep : Embeds (prepEmb (I := I)) (prepLabel R) R.prog (prog R P) := by
  intro l
  by_cases h : l = R.exit
  · exact Or.inr (h ▸ R.halt_exit)
  · exact Or.inl (by simp [prepLabel, h, prog])

private theorem embeds_dfs : Embeds (dfsEmb R) dfsLabel (ClosestLazyEnum.callable P)
    (prog R P) := by
  intro l
  cases l with
  | none => exact Or.inr rfl
  | some l => exact Or.inl rfl

/- The preserved size-loop inputs plus the two borrowed DFS words. -/
def st (ctx : List Bool) (k : ℕ) (pending out : List Bool) : K J (DfsK I) → List Bool
  | .prep j => update (inputs R.context R.binary R.unary ctx k) R.root pending j
  | .dfs .output => out
  | _ => []

private theorem input_eq (ctx : List Bool) (k : ℕ) :
    (trial R P).input ctx k = st R ctx k [] [] := by
  funext j
  cases j with
  | prep j =>
    by_cases hj : j = R.root
    · subst j; simp [ClosestSizeLoop.Trial.input, trial, st, R.rc, R.rb, R.ru]
    · simp [ClosestSizeLoop.Trial.input, trial, st, inputs, hj]
  | dfs j => cases j <;> rfl

omit [DecidableEq I] [DecidableEq A] [Fintype I] in
private theorem agree_prep (ctx : List Bool) (k : ℕ) :
    Agree (prepEmb (I := I)) (inputs R.context R.binary R.unary ctx k)
      (st R ctx k [] []) := by
  intro j
  by_cases hj : j = R.root
  · subst j; simp [prepEmb, st, inputs, R.rc, R.rb, R.ru]
  · simp [prepEmb, st, hj]

private theorem lift_prep (ctx : List Bool) (k : ℕ) (h : R.domain ctx k) :
    ∃ v, RunLe (prog R P) (R.cost ctx k)
      ⟨some (trial R P).entry, R.initial, (trial R P).input ctx k⟩
      ⟨some .begin, v, st R ctx k (rootWord (R.leafCtx ctx k) k) []⟩ := by
  obtain ⟨v, hr⟩ := R.runs ctx k h
  have hframe : Frame (prepEmb (I := I)) (st R ctx k [] [])
      (st R ctx k (rootWord (R.leafCtx ctx k) k) []) := by
    intro j hj
    cases j with
    | prep j => exact (hj j rfl).elim
    | dfs j => cases j <;> rfl
  have h := embed_to (M := prog R P) (embeds_prep R P) hr (agree_prep R (I := I) ctx k)
    (by intro j; simp [prepEmb, st]) hframe
  rw [input_eq]
  have hexit : prepLabel R R.exit = (.begin : Lab A (DfsLab B)) := by simp [prepLabel]
  exact ⟨v, hexit ▸ h⟩

/- The exact charged DFS clock at the prepared degree-`k` root. -/
noncomputable def dfsTime (ctx : List Bool) (k U : ℕ) : ℕ :=
  let C := ClosestLazyEnum.component P
  C.haltTime (rootWord ctx k).length (ClosestLazyEnum.payloadBound k ctx)
    (ClosestLazyEnum.frameBound k ctx) (ClosestLazyEnum.localBound k ctx U) ((k*k+1)^k)

private theorem ready_layout (ctx : List Bool) (k : ℕ) :
    TM2Callable.returnCfg none
        (initList (ClosestLazyEnum.component P).machine (rootWord ctx k)) =
      ⟨some dfsStart, false, update (fun _ => []) .pending (rootWord ctx k)⟩ := by
  erw [Host.initList_eq]
  rfl

omit [DecidableEq A] [Fintype I] in
private theorem agree_dfs (ctx : List Bool) (k : ℕ) (pending out : List Bool) :
    Agree (dfsEmb (I := I) R) (update (update (fun _ => []) .pending pending) .output out)
      (st R ctx k pending out) := by
  intro j
  cases j <;> simp [dfsEmb, dfsKey, st]

private theorem read_run (ctx : List Bool) (k : ℕ) (b : Bool) :
    RunLe (prog R P) 2 ⟨some .read, false, st R ctx k [] [b]⟩
      ⟨some ((trial R P).exit b), false, (trial R P).input ctx k⟩ := by
  have he : update (st (I := I) R ctx k [] [b]) (.dfs .output) [] = st R ctx k [] [] := by
    funext j
    cases j with
    | prep j => rfl
    | dfs j => cases j <;> rfl
  have h₁ : Run (prog R P) 1 ⟨some .read, false, st R ctx k [] [b]⟩
      ⟨some (.clear b), b, st R ctx k [] []⟩ :=
    by
      apply Run.single
      exact congrArg (fun s =>
        (⟨some (.clear b), b, s⟩ : TM2.Cfg _ (Lab A (DfsLab B)) Bool)) he
  have h₂ : Run (prog R P) 1 ⟨some (.clear b), b, st R ctx k [] []⟩
      ⟨some (.done b), false, st R ctx k [] []⟩ := Run.single rfl
  rw [input_eq]
  exact (h₁.trans h₂).le le_rfl

/- One size trial returns the exact lazy answer at the size loop's verdict label, with its three
original tapes restored. The root, DFS, and three administrative transitions are charged once. -/
theorem run (ctx : List Bool) (k U : ℕ) (h : R.domain ctx k) (leaf : Partial k k → Bool)
    (spec : ClosestLazyEnum.Correct P k (R.leafCtx ctx k) leaf U) :
    let T := trial R P
    let answer := enumSearch leaf k (rootNode k).2
    RunLe T.prog (R.cost ctx k + dfsTime P (R.leafCtx ctx k) k U + 3)
      ⟨some T.entry, T.initial, T.input ctx k⟩
      ⟨some (T.exit answer), false, T.input ctx k⟩ := by
  let C := R.leafCtx ctx k
  let W := rootWord C k
  let answer := enumSearch leaf k (rootNode k).2
  obtain ⟨v, h₁⟩ := lift_prep R P ctx k h
  have h₂ : RunLe (prog R P) 1 ⟨some .begin, v, st R ctx k W []⟩
      ⟨some (.dfs dfsStart), false, st R ctx k W []⟩ := (Run.single rfl).le le_rfl
  have raw := ClosestLazyEnum.root_return P C leaf spec (rootNode k) (root_valid k)
  change RunLe (ClosestLazyEnum.callable P) (dfsTime P C k U)
    (TM2Callable.returnCfg none (initList (ClosestLazyEnum.component P).machine W))
    ⟨some none, false, update (fun _ => []) .output [answer]⟩ at raw
  rw [ready_layout] at raw
  have ha := agree_dfs (I := I) R ctx k W []
  have hb := agree_dfs (I := I) R ctx k [] [answer]
  have hu : update (update (fun _ : DfsK I => ([] : List Bool)) .pending W) .output [] =
      update (fun _ => []) .pending W := by
    funext j; cases j <;> rfl
  have ht : update (update (fun _ : DfsK I => ([] : List Bool)) .pending []) .output [answer] =
      update (fun _ => []) .output [answer] := by
    funext j; cases j <;> rfl
  rw [hu] at ha
  rw [ht] at hb
  have hf : Frame (dfsEmb (I := I) R) (st R ctx k W []) (st R ctx k [] [answer]) := by
    intro j hj
    cases j with
    | prep j =>
      have hn : j ≠ R.root := fun he => hj .pending (by simp [dfsEmb, dfsKey, he])
      simp [st, hn]
    | dfs j =>
      cases j with
      | output => exact (hj .output rfl).elim
      | _ => rfl
  have h₃ := embed_to (M := prog R P) (embeds_dfs R P) raw ha hb hf
  have h₄ := read_run R P ctx k answer
  refine (((h₁.trans h₂).trans h₃).trans h₄).mono ?_
  change R.cost ctx k + 1 + dfsTime P C k U + 2 ≤ R.cost ctx k + dfsTime P C k U + 3
  omega

end Cslib.Complexity.ClosestSizeTrial
