/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PairedMinCut.Serialization
public import CSLibExt.Computability.Complexity.PairedMinCut.Params
public import CSLibExt.Computability.Complexity.PairedMinCut.CountTrue
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Prepare
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# The Independent Set to paired minimum cut map in polynomial time

One `TM2` machine, `Reduction.prog`, computes `independentSetToPairedMinCut` on raw bits, and the
reduction host turns its run into polynomial-time computability. With the correctness theorem
`independentSetDec_eq_pairedMinCutDec` and the NP-hardness of INDEPENDENT-SET, this proves that
minimum multiple s-t cut is NP-hard (`pairedMinCut_npHard`).

The machine composes existing components, each embedded on its own workspace:

1. `CliquePrepare` parses `1^k 0 1^n 0 bits`, checks the number of adjacency bits, and leaves `k`,
   `n` and the reversed adjacency bits. A comparison of two counters then rejects `k > n`.
2. `CountTrue` counts the true adjacency bits `m`, and `Params` computes `M = n + 1`,
   `B = M * m + (n - k)`, `P = B + 1` and `C = n + 1 + m`.
3. `Walk` emits the conflict gadgets from copies of `n` and `C`, and `Rewards` prepends the unit
   rewards.
4. `UnaryNat` writes `B` raw on the output, the complete edge list is framed in front of it, and
   `UnaryNat` writes `C` framed in front of that. This is the canonical encoding of the target
   instance (`Serialization.valid_serialization`).

Undecodable input, a wrong number of adjacency bits and `k > n` write the encoding of the fixed
rejected instance. Every run takes at most `50000 (|x| + 1)^4` steps (`Reduction.run`).

The reduction from INDEPENDENT-SET is derived here; the reference states the NP-hardness result.

## References

* W. Pan, D. Gong, D. Sun, and H. Luo, *HICANCER: accurate and complete cancer
  genome phasing with Hi-C reads*, Scientific Reports 11 (2021), 6609,
  Methods, Definition 1 and Theorem 1.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Reduction

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open CSLibExt.Complexity.NPComplete.PairedMinCut
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)

/-! ### Stacks, alphabets and labels -/

/-- **Stacks of the paired-cut reduction machine.** The workspaces of the parser, the true-bit
counter, the parameter calculation, the triangular walk and the numeric serializer, two scratch
stacks of the comparison of `k` with `n`, a copy scratch stack, the unit counter of the rewards
and the buffer that frames the edge list. -/
inductive K
  | prep (s : CliquePrepare.K) | count (s : CountTrue.K) | params (s : Params.K)
  | walk (s : Walk.K) | code (s : EmitSS.K)
  | t1 | t2 | tmp | unit | frame
  deriving DecidableEq

instance : Fintype K where
  elems := {K.t1, .t2, .tmp, .unit, .frame} ∪ Finset.univ.image K.prep ∪
    Finset.univ.image K.count ∪ Finset.univ.image K.params ∪ Finset.univ.image K.walk ∪
    Finset.univ.image K.code
  complete k := by cases k <;> simp

/-- **Stack alphabets of the paired-cut reduction machine.** Each stage keeps its own alphabets,
the framing buffer holds bits, and the other added stacks hold unary symbols. -/
@[reducible] def Γ : K → Type
  | .prep s => CliquePrepare.Γ s
  | .count s => CountTrue.Γ s
  | .params s => Params.Γ s
  | .walk s => Walk.Γ s
  | .code s => EmitSS.Γ s
  | .frame => Bool
  | _ => Sym

/-- The two numeric serialization sites: the raw bound `B` and the framed pair count `C`. -/
inductive Phase | b | c
  deriving DecidableEq

instance : Fintype Phase := Fintype.ofList [.b, .c] (by intro p; cases p <;> decide)

/-- **Labels of the paired-cut reduction machine.** The labels of the embedded parser, counter,
parameter calculation, walk, rewards and serializer, the comparison of `k` with `n`, the counter
copies, the framing of the edge list, the rejection and the halting label. -/
inductive Lab
  | prep (l : CliquePrepare.Lab) | cmp | cmpA (o : Ordering) | cmpB (o : Ordering)
  | count (l : CountTrue.Lab) | params (l : Params.Lab)
  | cpI | rsI | cpA | rsA | incU
  | walk (l : Walk.Lab) | rew (l : Rewards.Lab)
  | code (p : Phase) (l : UnaryNat.Lab)
  | edges | unrev | bad | done
  deriving DecidableEq

/-- The labels of the machine that belong to no embedded stage and take no argument. The labels
`Lab.cmpA o` and `Lab.cmpB o` belong to no embedded stage either; `labEquiv` lists them
separately. -/
inductive Glue | cmp | cpI | rsI | cpA | rsA | incU | edges | unrev | bad | done
  deriving DecidableEq

instance : Fintype Glue :=
  Fintype.ofList [.cmp, .cpI, .rsI, .cpA, .rsA, .incU, .edges, .unrev, .bad, .done]
    (by intro m; cases m <;> decide)

/-- The labels as a sum of the stage label types, which enumerates them. -/
def labEquiv : Lab ≃ Glue ⊕ CliquePrepare.Lab ⊕ Ordering ⊕ Ordering ⊕ CountTrue.Lab ⊕
    Params.Lab ⊕ Walk.Lab ⊕ Rewards.Lab ⊕ (Phase × UnaryNat.Lab) where
  toFun
    | .cmp => .inl .cmp | .cpI => .inl .cpI | .rsI => .inl .rsI | .cpA => .inl .cpA
    | .rsA => .inl .rsA | .incU => .inl .incU | .edges => .inl .edges | .unrev => .inl .unrev
    | .bad => .inl .bad | .done => .inl .done
    | .prep l => .inr (.inl l)
    | .cmpA o => .inr (.inr (.inl o))
    | .cmpB o => .inr (.inr (.inr (.inl o)))
    | .count l => .inr (.inr (.inr (.inr (.inl l))))
    | .params l => .inr (.inr (.inr (.inr (.inr (.inl l)))))
    | .walk l => .inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))
    | .rew l => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))
    | .code p l => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (p, l))))))))
  invFun
    | .inl .cmp => .cmp | .inl .cpI => .cpI | .inl .rsI => .rsI | .inl .cpA => .cpA
    | .inl .rsA => .rsA | .inl .incU => .incU | .inl .edges => .edges | .inl .unrev => .unrev
    | .inl .bad => .bad | .inl .done => .done
    | .inr (.inl l) => .prep l
    | .inr (.inr (.inl o)) => .cmpA o
    | .inr (.inr (.inr (.inl o))) => .cmpB o
    | .inr (.inr (.inr (.inr (.inl l)))) => .count l
    | .inr (.inr (.inr (.inr (.inr (.inl l))))) => .params l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))) => .walk l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))) => .rew l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (p, l)))))))) => .code p l
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with m | l | o | o | l | l | l | l | ⟨p, l⟩
    · cases m <;> rfl
    all_goals rfl

instance : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

/-! ### Stage embeddings -/

/-- The parser runs on its own workspace. -/
def prepEmb : SEmb CliquePrepare.Γ Γ where
  e := K.prep
  inj _ _ h := K.prep.inj h
  ι _ := Equiv.refl _

/-- The true-bit counter reads the parser's reversed adjacency bits; its other stacks are its
own. -/
def countSlot : CountTrue.K → K
  | .input => .prep .matrix
  | s => .count s

/-- The stack embedding of the true-bit counter. -/
def countEmb : SEmb CountTrue.Γ Γ where
  e := countSlot
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> exact Equiv.refl _

/-- The parameter calculation reads the parser's `n` and `k` and the true-bit count; its other
stacks are its own. -/
def paramsSlot : Params.K → K
  | .n => .prep .n
  | .k => .prep .sizeK
  | .m => .count .count
  | j => .params j

/-- The stack embedding of the parameter calculation. -/
def paramsEmb : SEmb Params.Γ Γ where
  e := paramsSlot
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι j := by cases j <;> exact Equiv.refl _

/-- The walk reads the parser's reversed adjacency bits and `n`, and the parameters `M` and `P`;
its other stacks are its own. -/
def walkSlot : Walk.K → K
  | .r .bits => .prep .matrix
  | .r .nst => .prep .n
  | .r .mst => .params .M
  | .r .pst => .params .P
  | s => .walk s

/-- The stack embedding of the walk. -/
def walkEmb : SEmb Walk.Γ Γ where
  e := walkSlot
  inj a b h := by
    rcases a with a | _ | _ <;> rcases b with b | _ | _ <;>
      (try cases a) <;> (try cases b) <;> cases h <;> rfl
  ι k := by
    cases k with
    | r k => cases k <;> exact Equiv.refl _
    | _ => exact Equiv.refl _

/-- The rewards count down the walk's recovered `n`, use the parser's `n` as the anchor, and share
the walk's emission workspace and edge buffer. -/
def rewSlot : Rewards.K → K
  | .v => .walk .d
  | .anchor => .prep .n
  | .unit => .unit
  | .we k => .walk (.r (.we k))

/-- The stack embedding of the rewards. -/
def rewEmb : SEmb Rewards.Γ Γ where
  e := rewSlot
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> exact Equiv.refl _

/-- Each serialization site consumes its own parameter counter: `B` or `C`. -/
def codeSlot (p : Phase) : EmitSS.K → K
  | .A => match p with | .b => .params .B | .c => .params .C
  | s => .code s

/-- The stack embedding of a serialization site. -/
def codeEmb (p : Phase) : SEmb EmitSS.Γ Γ where
  e := codeSlot p
  inj a b h := by cases p <;> cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases p <;> cases k <;> exact Equiv.refl _

/-! ### Label routing and program -/

/-- A successful parse continues with the comparison; a failed parse is rejected. -/
def prepLabel : CliquePrepare.Lab → Lab
  | .good => .cmp
  | .bad => .bad
  | l => .prep l

/-- After the comparison, `k > n` is rejected; otherwise the true-bit counter starts. -/
def cmpOut : Ordering → Lab
  | .gt => .bad
  | _ => .count .scan

/-- The counter continues with the parameter calculation. -/
def countLabel : CountTrue.Lab → Lab
  | .done => .params .cpM
  | l => .count l

/-- The parameter calculation continues with the counter copies. -/
def paramsLabel : Params.Lab → Lab
  | .done => .cpI
  | l => .params l

/-- The walk continues with the rewards. -/
def walkLabel : Walk.Lab → Lab
  | .done => .rew .head
  | l => .walk l

/-- The rewards continue with the raw bound. -/
def rewLabel : Rewards.Lab → Lab
  | .done => .code .b (.emit .hv)
  | l => .rew l

/-- The bound `B` is written raw; the pair count `C` is written framed. -/
def framed : Phase → Bool
  | .b => false
  | .c => true

/-- The raw bound continues with the edge list; the framed pair count halts. -/
def codeLabel (p : Phase) : UnaryNat.Lab → Lab
  | .done => match p with | .b => .edges | .c => .done
  | l => .code p l

/-- The canonical encoding of the fixed rejected instance. -/
def badBits : List Bool := bitEncode ((1, [(((0, true), (0, false)), 1)], 0) : Instance)

/-- **The paired-cut reduction machine.** It parses `1^k 0 1^n 0 bits`, checking the number of
adjacency bits, and compares `k` with `n`. It counts the true adjacency bits `m`, computes
`M = n + 1`, `B = M * m + (n - k)`, `P = B + 1` and `C = n + 1 + m`, copies `n` and `C` into the
walk's row and auxiliary counters, runs the reverse triangular walk, which emits the conflict
gadgets, and prepends the unit rewards. It then writes `B` raw on the output, frames the
complete edge list in front of it and writes `C` framed in front of that. Undecodable input, a
wrong number of adjacency bits and `k > n` lead to `bad`, which writes the encoding of the fixed
rejected instance. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .prep l => mapS prepEmb prepLabel (CliquePrepare.prog l)
  | .cmp => cmpStep (.prep .sizeK) (.prep .n) .t1 .t2 EmitSS.U EmitSS.U .cmp
      (.cmpA .lt) (.cmpA .eq) (.cmpA .gt)
  | .cmpA o => xfer .t1 [⟨.prep .sizeK, EmitSS.U⟩] (.cmpA o) (.cmpB o)
  | .cmpB o => xfer .t2 [⟨.prep .n, EmitSS.U⟩] (.cmpB o) (cmpOut o)
  | .count l => mapS countEmb countLabel (CountTrue.prog l)
  | .params l => mapS paramsEmb paramsLabel (Params.prog l)
  | .cpI => xfer (.prep .n) [⟨.walk (.r .i), EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] .cpI .rsI
  | .rsI => xfer .tmp [⟨.prep .n, EmitSS.U⟩] .rsI .cpA
  | .cpA => xfer (.params .C) [⟨.walk (.r .aux), EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] .cpA .rsA
  | .rsA => xfer .tmp [⟨.params .C, EmitSS.U⟩] .rsA .incU
  | .incU => incr .unit EmitSS.U (.walk .head)
  | .walk l => mapS walkEmb walkLabel (Walk.prog l)
  | .rew l => mapS rewEmb rewLabel (Rewards.prog l)
  | .code p l => mapS (codeEmb p) (codeLabel p) (UnaryNat.prog (framed p) l)
  | .edges => emitFrame (.walk (.r (.we (.bool .out)))) .frame some id .edges .unrev
  | .unrev => moveB .frame (.code .O) some id .unrev (.code .c (.emit .hv))
  | .bad => emitR (.code .O) badBits .done
  | .done => .halt

private theorem prep_ok : Embeds prepEmb prepLabel CliquePrepare.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem count_ok : Embeds countEmb countLabel CountTrue.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem params_ok : Embeds paramsEmb paramsLabel Params.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem walk_ok : Embeds walkEmb walkLabel Walk.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem rew_ok : Embeds rewEmb rewLabel Rewards.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem code_ok (p : Phase) :
    Embeds (codeEmb p) (codeLabel p) (UnaryNat.prog (framed p)) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Phase layout -/

/-- Exact layout after parsing. `G` is the parser's remaining workspace, which no later stage
reads or writes. -/
private def lay (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) :
    (j : K) → List (Γ j)
  | .prep .matrix => mat
  | .prep .sizeK => cnt EmitSS.U k
  | .prep .n => cnt EmitSS.U n
  | .prep s => G s
  | .count .count => cnt EmitSS.U m
  | .params .M => cnt EmitSS.U M
  | .params .B => cnt EmitSS.U B
  | .params .P => cnt EmitSS.U P
  | .params .C => cnt EmitSS.U C
  | .walk (.r .i) => cnt EmitSS.U wi
  | .walk (.r .aux) => cnt EmitSS.U wa
  | .walk .d => cnt EmitSS.U wd
  | .walk (.r (.we (.bool .out))) => ed
  | .code .O => out
  | .unit => cnt EmitSS.U u
  | _ => []

end CSLibExt.Complexity.NPComplete.PairedMinCut.Reduction

open Lean Meta Elab Tactic in
/-- Case-split every local whose type is one of the given stack-index types, recursively. -/
private meta partial def splitStacks (types : Array Name) (g : MVarId) :
    MetaM (List MVarId) :=
  g.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if let some n := ty.getAppFn.constName? then
        if types.contains n then
          let subgoals ← g.cases decl.fvarId
          let mut res : List MVarId := []
          for sg in subgoals do
            res := res ++ (← splitStacks types sg.mvarId)
          return res
    return [g]

open Lean Meta Elab Tactic in
/-- Split every stack index of the machine and of its stages into constructors. -/
local elab "split_stacks" : tactic => do
  let types := #[``CSLibExt.Complexity.NPComplete.PairedMinCut.Reduction.K,
    ``Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.K,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.CountTrue.K,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.Params.K,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.Walk.K,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.Row.K,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.Rewards.K,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.EmitWeightedEdge.K,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.EmitWeightedEdge.CK,
    ``CSLibExt.Complexity.NPComplete.PairedMinCut.EmitWeightedEdge.BK,
    ``Cslib.Complexity.Karp.EmitSS.K]
  let gs ← getGoals
  let mut out : List MVarId := []
  for g in gs do
    out := out ++ (← splitStacks types g)
  setGoals out

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Reduction

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open CSLibExt.Complexity.NPComplete.PairedMinCut
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)

/-- A stage's end state is determined by its own final state on its image and by the frame
condition elsewhere. -/
private theorem eq_of_agree_frame {K₁ : Type} {Γ₁ : K₁ → Type} {E : SEmb Γ₁ Γ}
    {S T R : (j : K) → List (Γ j)} {L : (k : K₁) → List (Γ₁ k)}
    (hA : Agree E L T) (hF : Frame E S T)
    (hin : ∀ k, R (E.e k) = (L k).map (E.ι k))
    (hout : ∀ j, (∀ k, E.e k ≠ j) → R j = S j) : T = R := by
  funext j
  by_cases h : ∃ k, E.e k = j
  · obtain ⟨k, rfl⟩ := h
    rw [hA k, hin k]
  · have h' : ∀ k, E.e k ≠ j := fun k hk => h ⟨k, hk⟩
    rw [hF j h', hout j h']

/-- The embedded view of the host stacks. -/
private def pull {K₁ : Type} {Γ₁ : K₁ → Type} (E : SEmb Γ₁ Γ) (S : (j : K) → List (Γ j)) :
    (k : K₁) → List (Γ₁ k) :=
  fun k => (S (E.e k)).map (E.ι k).symm

private theorem agree_pull {K₁ : Type} {Γ₁ : K₁ → Type} (E : SEmb Γ₁ Γ)
    (S : (j : K) → List (Γ j)) : Agree E (pull E S) S := by
  intro k
  simp [pull, List.map_map, Function.comp_def]

/-! ### Layout updates for the direct phases -/

private theorem upd_wi (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (x : ℕ) :
    update (lay G mat k n m M B P C wi wa wd ed u out) (.walk (.r .i)) (cnt EmitSS.U x) =
      lay G mat k n m M B P C x wa wd ed u out := by
  funext j; split_stacks <;> rfl

private theorem upd_wa (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (x : ℕ) :
    update (lay G mat k n m M B P C wi wa wd ed u out) (.walk (.r .aux)) (cnt EmitSS.U x) =
      lay G mat k n m M B P C wi x wd ed u out := by
  funext j; split_stacks <;> rfl

private theorem upd_u (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (x : ℕ) :
    update (lay G mat k n m M B P C wi wa wd ed u out) .unit (cnt EmitSS.U x) =
      lay G mat k n m M B P C wi wa wd ed x out := by
  funext j; split_stacks <;> rfl

/-! ### Phase runs -/

/-- Comparing `k` with `n` restores both counters. -/
private theorem cmp_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (v : Bool) :
    Run prog (3 * min k n + 3 + (if k = n then 0 else 1))
      ⟨some .cmp, v, lay G mat k n m M B P C wi wa wd ed u out⟩
      ⟨some (cmpOut (compare k n)), false, lay G mat k n m M B P C wi wa wd ed u out⟩ :=
  cmp_run (M := prog) (a := K.prep .sizeK) (b := K.prep .n) (ta := K.t1) (tb := K.t2)
    (self := Lab.cmp) (r := Lab.cmpA) (rB := Lab.cmpB) (out := cmpOut) rfl (fun _ => rfl)
    (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    k n v _ rfl rfl rfl rfl

/-- The rejected instance is written in one step. -/
private theorem bad_run (v : Bool) (S : (j : K) → List (Γ j)) :
    Run prog 1 ⟨some .bad, v, S⟩
      ⟨some .done, v, update S (.code .O) (badBits ++ S (.code .O))⟩ :=
  emitR_run rfl v S

/-- Count the true adjacency bits, preserving them. -/
private theorem count_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (2 * mat.length + 2)
      ⟨some (.count .scan), v, lay G mat k n 0 M B P C wi wa wd ed u out⟩
      ⟨some (.params .cpM), w, lay G mat k n (mat.count true) M B P C wi wa wd ed u out⟩ := by
  have hr := CountTrue.run mat 0 v
  rw [Nat.zero_add] at hr
  have hA : Agree countEmb (CountTrue.st mat [] 0) (lay G mat k n 0 M B P C wi wa wd ed u out) := by
    intro j; cases j <;> exact (List.map_id _).symm
  obtain ⟨T, hT, hA', hF⟩ := runLe_embed countLabel count_ok (hr.le le_rfl) hA
  refine ⟨false, ?_⟩
  rw [eq_of_agree_frame hA' hF
    (R := lay G mat k n (mat.count true) M B P C wi wa wd ed u out) ?_ ?_] at hT
  · exact hT
  · intro j; cases j <;> exact (List.map_id _).symm
  · intro j hj; split_stacks <;> first | rfl | exact absurd rfl (hj .count)

/-- Compute `M`, `B`, `P` and `C`, preserving `n`, `k` and the count. -/
private theorem params_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s))
    (mat : List Bool)
    (k n m wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (20 * (n + k + m + 1) ^ 2)
      ⟨some (.params .cpM), v, lay G mat k n m 0 0 0 0 wi wa wd ed u out⟩
      ⟨some .cpI, w, lay G mat k n m (n + 1) ((n + 1) * m + (n - k))
        ((n + 1) * m + (n - k) + 1) (n + 1 + m) wi wa wd ed u out⟩ := by
  obtain ⟨w, hr⟩ := Params.run n k m v
  have hA : Agree paramsEmb (Params.st n k m 0 0 0 0 0)
      (lay G mat k n m 0 0 0 0 wi wa wd ed u out) := by
    intro j; cases j <;> exact (List.map_id _).symm
  obtain ⟨T, hT, hA', hF⟩ := runLe_embed paramsLabel params_ok hr hA
  refine ⟨w, ?_⟩
  rw [eq_of_agree_frame hA' hF (R := lay G mat k n m (n + 1) ((n + 1) * m + (n - k))
    ((n + 1) * m + (n - k) + 1) (n + 1 + m) wi wa wd ed u out) ?_ ?_] at hT
  · exact hT
  · intro j; cases j <;> exact (List.map_id _).symm
  · intro j hj
    split_stacks <;> first | rfl | exact absurd rfl (hj .M) | exact absurd rfl (hj .B) |
      exact absurd rfl (hj .P) | exact absurd rfl (hj .C)

/-- Copy `n` into the walk's row counter and `C` into its auxiliary counter; set the unit. -/
private theorem copies_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s))
    (mat : List Bool)
    (k n m M B P C wd : ℕ) (ed : List Bool) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (2 * n + 2 * C + 5)
      ⟨some .cpI, v, lay G mat k n m M B P C 0 0 wd ed 0 out⟩
      ⟨some (.walk .head), w, lay G mat k n m M B P C n C wd ed 1 out⟩ := by
  have r₁ := copy_run (M := prog) (l₁ := .cpI) (l₂ := .rsI) (next := .cpA) rfl rfl
    (by decide) (by decide) (by decide) n 0 v (lay G mat k n m M B P C 0 0 wd ed 0 out)
    rfl rfl rfl
  rw [Nat.add_zero, upd_wi] at r₁
  have r₂ := copy_run (M := prog) (l₁ := .cpA) (l₂ := .rsA) (next := .incU) rfl rfl
    (by decide) (by decide) (by decide) C 0 (Flag.tag false)
    (lay G mat k n m M B P C n 0 wd ed 0 out) rfl rfl rfl
  rw [Nat.add_zero, upd_wa] at r₂
  have r₃ := incr_run_cnt (M := prog) (self := .incU) rfl (Flag.tag false)
    (S := lay G mat k n m M B P C n C wd ed 0 out) (n := 0) rfl
  rw [upd_u] at r₃
  exact ⟨_, ((r₁.trans r₂).trans r₃).le (by omega)⟩

/-- The triangular walk over the reversed bits, from the copied counters. -/
private theorem walk_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C c : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (v : Bool)
    (hlen : mat.length = (pairs n).length) :
    ∃ w, RunLe prog (n * (n * (3000 * (4 * n + M + P + c) + 4404) + (6 * n + 10)) + 1)
      ⟨some (.walk .head), v, lay G mat k n m M B P C n c 0 ed u out⟩
      ⟨some (.rew .head), w, lay G [] k n m M B P C 0 (Walk.emitPrefix n M P n mat c ed).1 n
        (Walk.emitPrefix n M P n mat c ed).2 u out⟩ := by
  have hrev : mat.length = (CliqueWalk.revPairsPrefix n n).length := by
    rw [CliqueWalk.revPairs_eq, List.length_reverse, hlen]
  obtain ⟨w, hr⟩ := Walk.run n M P n c le_rfl mat ed v hrev
  rw [Nat.sub_self] at hr
  have hA : Agree walkEmb (Walk.st n M P mat n 0 0 0 c ed)
      (lay G mat k n m M B P C n c 0 ed u out) := by
    intro j; split_stacks <;> exact (List.map_id _).symm
  obtain ⟨T, hT, hA', hF⟩ := runLe_embed walkLabel walk_ok hr hA
  refine ⟨w, ?_⟩
  rw [eq_of_agree_frame hA' hF (R := lay G [] k n m M B P C 0
    (Walk.emitPrefix n M P n mat c ed).1 n (Walk.emitPrefix n M P n mat c ed).2 u out) ?_ ?_] at hT
  · exact hT
  · intro j; split_stacks <;> exact (List.map_id _).symm
  · intro j hj
    split_stacks <;> first | rfl | exact absurd rfl (hj (.r .bits)) |
      exact absurd rfl (hj (.r .i)) |
      exact absurd rfl (hj (.r .aux)) | exact absurd rfl (hj .d) |
      exact absurd rfl (hj (.r (.we (.bool .out))))

/-- All unit rewards, prepended to the walk's gadget stream. -/
private theorem rew_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi a : ℕ) (ed : List Bool) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (n * (760 * (n + n + 1) + 1101) + 1)
      ⟨some (.rew .head), v, lay G mat k n m M B P C wi a n ed 1 out⟩
      ⟨some (.code .b (.emit .hv)), w,
        lay G mat k n m M B P C wi a 0 (bitEncode (Rewards.rewards n n) ++ ed) 1 out⟩ := by
  obtain ⟨w, hr⟩ := Rewards.run n n ed v
  have hA : Agree rewEmb (Rewards.st n n ed) (lay G mat k n m M B P C wi a n ed 1 out) := by
    intro j; split_stacks <;> exact (List.map_id _).symm
  obtain ⟨T, hT, hA', hF⟩ := runLe_embed rewLabel rew_ok hr hA
  refine ⟨w, ?_⟩
  rw [eq_of_agree_frame hA' hF (R := lay G mat k n m M B P C wi a 0
    (bitEncode (Rewards.rewards n n) ++ ed) 1 out) ?_ ?_] at hT
  · exact hT
  · intro j; split_stacks <;> exact (List.map_id _).symm
  · intro j hj
    split_stacks <;> first | rfl | exact absurd rfl (hj .v) |
      exact absurd rfl (hj (.we (.bool .out)))

/-- Serialize the bound `B` raw onto the output. -/
private theorem codeB_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (710 * B + 306)
      ⟨some (.code .b (.emit .hv)), v, lay G mat k n m M B P C wi wa wd ed u out⟩
      ⟨some .edges, w, lay G mat k n m M 0 P C wi wa wd ed u
        (Computability.encodeNat B ++ out)⟩ := by
  let S := lay G mat k n m M B P C wi wa wd ed u out
  have h1 : pull (codeEmb .b) S .A = cnt EmitSS.U B := List.map_id _
  have h2 : pull (codeEmb .b) S .H = [] := rfl
  have h3 : pull (codeEmb .b) S .T = [] := rfl
  have h4 : pull (codeEmb .b) S .O = out := List.map_id _
  have h5 : pull (codeEmb .b) S .X = [] := rfl
  obtain ⟨w, U, hr, hO, hA, hH, hT, hX, hU⟩ :=
    UnaryNat.run_raw B out v (pull (codeEmb .b) S) h1 h2 h3 h4 h5
  obtain ⟨T, hT', hA', hF⟩ := runLe_embed (codeLabel .b) (code_ok .b) hr (agree_pull _ S)
  refine ⟨w, ?_⟩
  rw [eq_of_agree_frame hA' hF (R := lay G mat k n m M 0 P C wi wa wd ed u
    (Computability.encodeNat B ++ out)) ?_ ?_] at hT'
  · exact hT'
  · intro j
    cases j
    case A => rw [hA]; rfl
    case O => rw [hO]; exact (List.map_id _).symm
    case H => rw [hH]; rfl
    case T => rw [hT]; rfl
    case X => rw [hX]; rfl
    all_goals (rw [hU _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl)
  · intro j hj
    split_stacks <;> first | rfl | exact absurd rfl (hj .A) | exact absurd rfl (hj .O)

/-- Serialize the header `C` framed onto the output. -/
private theorem codeC_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (710 * C + 306)
      ⟨some (.code .c (.emit .hv)), v, lay G mat k n m M B P C wi wa wd ed u out⟩
      ⟨some .done, w, lay G mat k n m M B P 0 wi wa wd ed u
        (delimit (Computability.encodeNat C) ++ out)⟩ := by
  let S := lay G mat k n m M B P C wi wa wd ed u out
  have h1 : pull (codeEmb .c) S .A = cnt EmitSS.U C := List.map_id _
  have h2 : pull (codeEmb .c) S .H = [] := rfl
  have h3 : pull (codeEmb .c) S .T = [] := rfl
  have h4 : pull (codeEmb .c) S .O = out := List.map_id _
  obtain ⟨U, hr, hO, hA, hH, hT, hU⟩ :=
    UnaryNat.run_framed C out v (pull (codeEmb .c) S) h1 h2 h3 h4
  obtain ⟨T, hT', hA', hF⟩ := runLe_embed (codeLabel .c) (code_ok .c) hr (agree_pull _ S)
  refine ⟨false, ?_⟩
  rw [eq_of_agree_frame hA' hF (R := lay G mat k n m M B P 0 wi wa wd ed u
    (delimit (Computability.encodeNat C) ++ out)) ?_ ?_] at hT'
  · exact hT'.mono (by omega)
  · intro j
    cases j
    case A => rw [hA]; rfl
    case O => rw [hO]; exact (List.map_id _).symm
    case H => rw [hH]; rfl
    case T => rw [hT]; rfl
    all_goals (rw [hU _ (by decide) (by decide) (by decide) (by decide)]; rfl)
  · intro j hj
    split_stacks <;> first | rfl | exact absurd rfl (hj .A) | exact absurd rfl (hj .O)

/-- Frame the complete reward and gadget stream onto the output. -/
private theorem edges_stage (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (mat : List Bool)
    (k n m M B P C wi wa wd : ℕ) (ed : List Bool) (u : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (3 * ed.length + 3)
      ⟨some .edges, v, lay G mat k n m M B P C wi wa wd ed u out⟩
      ⟨some (.code .c (.emit .hv)), w,
        lay G mat k n m M B P C wi wa wd [] u (delimit ed ++ out)⟩ := by
  let S := lay G mat k n m M B P C wi wa wd ed u out
  obtain ⟨S₁, r₁, h₁a, h₁b, h₁k⟩ := emitFrame_run (M := prog) (self := .edges) (next := .unrev)
    (a := .walk (.r (.we (.bool .out)))) (b := .frame) (d := some) (g := id) rfl (by decide) id
    (fun _ => rfl) ed [] v S rfl (by rw [List.map_id, List.append_nil]; rfl)
  have h₁b' : S₁ .frame = (delimit ed).reverse ++ [] := by
    rw [h₁b, List.map_id]; rfl
  obtain ⟨w, S₂, r₂, h₂a, h₂b, h₂k⟩ := moveB_run (M := prog) (self := .unrev)
    (next := .code .c (.emit .hv)) (a := .frame) (b := .code .O) (d := some) (g := id) rfl
    (by decide) (delimit ed).reverse (delimit ed).reverse [] false S₁ h₁b' rfl rfl
  have hfin : S₂ = lay G mat k n m M B P C wi wa wd [] u (delimit ed ++ out) := by
    funext j
    by_cases hja : j = .walk (.r (.we (.bool .out)))
    · subst hja; rw [h₂k _ (by decide) (by decide), h₁a]; rfl
    by_cases hjf : j = .frame
    · subst hjf; rw [h₂a]; rfl
    by_cases hjo : j = .code .O
    · subst hjo
      rw [h₂b, h₁k _ (by decide) (by decide), List.map_id, List.reverse_reverse]
      rfl
    rw [h₂k j hjf hjo, h₁k j hja hjf]
    revert hja hjf hjo
    split_stacks <;> intro h₁ h₂ h₃ <;> first | rfl | exact absurd rfl h₁ | exact absurd rfl h₃
  refine ⟨w, ?_⟩
  rw [← hfin]
  refine (r₁.trans r₂).le ?_
  simp only [List.length_reverse, length_delimit]
  omega

/-! ### Parsing, initial state and the rejected map -/

/-- The initial stacks: the raw input on the parser's input stack and every other stack empty. -/
def init (x : List Bool) : (j : K) → List (Γ j)
  | .prep p => CliquePrepare.init x p
  | _ => []

private theorem agree_init (x : List Bool) : Agree prepEmb (CliquePrepare.init x) (init x) := by
  intro s; exact (List.map_id _).symm

private theorem mem_parse {x bits : List Bool} {k n : ℕ}
    (h : CliquePrepare.parse x = some (k, n, bits)) :
    decodeKG x = some (k, n, bits) ∧ bits.length = (pairs n).length := by
  unfold CliquePrepare.parse at h
  exact (Option.filter_eq_some_iff.mp h).imp_right (by simp)

/-- Every input the parser rejects maps to the fixed rejected instance. -/
private theorem output_of_parse_none {x : List Bool} (h : CliquePrepare.parse x = none) :
    independentSetToPairedMinCut x = badBits := by
  unfold CliquePrepare.parse at h
  cases hd : decodeKG x with
  | none => exact independentSetToPairedMinCut_of_decode_none x hd
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [hd] at h
    rw [decodeKG_eq_some_iff.mp hd]
    apply independentSetToPairedMinCut_invalid
    rintro ⟨hl, -⟩
    simp [hl] at h

/-! ### Length of the weighted-edge stream -/

private theorem bitEncode_cons' {α : Type} [MetaMathlibExt.BitstringEncoding α] (a : α)
    (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem bitEncode_append' {α : Type} [MetaMathlibExt.BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, bitEncode_cons', bitEncode_cons', ih, List.append_assoc]

private theorem length_bitEncode_edge (a b w : ℕ) (s t : Bool) :
    (bitEncode ((((a, s), (b, t)), w) : WeightedEdge)).length ≤ 8 * a + 4 * b + w + 15 := by
  change (delimit (delimit (delimit (Computability.encodeNat a) ++ [s]) ++
    (delimit (Computability.encodeNat b) ++ [t])) ++ Computability.encodeNat w).length ≤ _
  simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
  have ha := EmitSS.encodeNat_length_le a
  have hb := EmitSS.encodeNat_length_le b
  have hw := EmitSS.encodeNat_length_le w
  omega

/-- A list of weighted edges with all endpoint indices and weights at most `X`. -/
private theorem length_bitEncode_edges (X : ℕ) : ∀ l : List WeightedEdge,
    (∀ e ∈ l, e.1.1.1 ≤ X ∧ e.1.2.1 ≤ X ∧ e.2 ≤ X) →
    (bitEncode l).length ≤ l.length * (26 * X + 31)
  | [], _ => Nat.zero_le _
  | ((((a, s), (b, t)), w) :: l), h => by
    rw [bitEncode_cons', List.length_append, length_delimit, List.length_cons]
    have hsucc : (l.length + 1) * (26 * X + 31) = l.length * (26 * X + 31) + (26 * X + 31) :=
      Nat.succ_mul _ _
    have he := length_bitEncode_edge a b w s t
    obtain ⟨h1, h2, h3⟩ := h _ List.mem_cons_self
    have ih := length_bitEncode_edges X l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    dsimp only at h1 h2 h3
    omega

private theorem length_flatMap_four {α β : Type} (l : List α) (f g h i : α → β) :
    (l.flatMap fun t => [f t, g t, h t, i t]).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega

/-- The complete reward and gadget stream has polynomially bounded length. -/
private theorem stream_length_le (n P : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length)
    (hP : 1 ≤ P) :
    (bitEncode (Rewards.rewards n n) ++
      (Walk.emitPrefix n (n + 1) P n bits.reverse
        (n + 1 + ((pairs n).filter fun e => adjBits n bits e.1 e.2).length) []).2).length ≤
      (n + 4 * ((pairs n).filter fun e => adjBits n bits e.1 e.2).length) *
        (26 * (n + 1 + ((pairs n).filter fun e => adjBits n bits e.1 e.2).length + P) + 31) := by
  have hw := Encoding.walk_bridge_found n (n + 1) P bits [] hlen
  dsimp only at hw
  rw [hw]
  dsimp only
  rw [List.append_nil, ← bitEncode_append']
  set found := (pairs n).filter fun e => adjBits n bits e.1 e.2 with hfound
  refine le_trans (length_bitEncode_edges (n + 1 + found.length + P) _ ?_) (le_of_eq ?_)
  · intro e he
    rcases List.mem_append.mp he with hr | hg
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have := List.mem_range.mp hv
      dsimp only
      omega
    · obtain ⟨⟨⟨a, b⟩, i⟩, ht, he'⟩ := List.mem_flatMap.mp hg
      have hi := (List.mem_zipIdx ht).2.1
      have hp : (a, b) ∈ found := by
        have h : ((a, b), i).1 ∈ found.zipIdx.map Prod.fst := List.mem_map.mpr ⟨_, ht, rfl⟩
        simpa using h
      have hab := mem_pairs.mp (List.mem_filter.mp hp).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [List.length_append, length_flatMap_four, List.length_zipIdx]
    simp [Rewards.rewards]

/-! ### Arithmetic of the time bound -/

private theorem arith_bound (N n k m b B C E : ℕ) (hN : n + k + b + 3 ≤ N) (hm : m ≤ b)
    (hB : B ≤ (n + 1) * m + n) (hC : C = n + 1 + m)
    (hE : E ≤ (n + 4 * m) * (26 * (C + (B + 1)) + 31)) :
    2 * b + 2 + 20 * (n + k + m + 1) ^ 2 + (2 * n + 2 * C + 5) +
      (n * (n * (3000 * (4 * n + (n + 1) + (B + 1) + C) + 4404) + (6 * n + 10)) + 1) +
      (n * (760 * (n + n + 1) + 1101) + 1) + (710 * B + 306) + (3 * E + 3) +
      (710 * C + 306) ≤ 40000 * N ^ 4 := by
  subst hC
  have hN1 : 1 ≤ N := by omega
  have hn : n ≤ N := by omega
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = N * N := ⟨_, rfl⟩
  obtain ⟨N3, hN3⟩ : ∃ N3, N3 = N * N2 := ⟨_, rfl⟩
  obtain ⟨N4, hN4⟩ : ∃ N4, N4 = N * N3 := ⟨_, rfl⟩
  have hp4 : N ^ 4 = N4 := by rw [hN4, hN3, hN2]; ring
  have hNN2 : N ≤ N2 := by rw [hN2]; exact Nat.le_mul_of_pos_left N hN1
  have hN2N3 : N2 ≤ N3 := by rw [hN3]; exact Nat.le_mul_of_pos_left N2 hN1
  have hN3N4 : N3 ≤ N4 := by rw [hN4]; exact Nat.le_mul_of_pos_left N3 hN1
  have hB2 : B ≤ N2 := by
    have h1 : (n + 1) * m + n ≤ (n + 1) * (m + 1) := by ring_nf; omega
    have h2 : (n + 1) * (m + 1) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    rw [hN2]; omega
  have hsq : (n + k + m + 1) ^ 2 ≤ N2 := by
    rw [hN2, ← pow_two]; exact Nat.pow_le_pow_left (by omega) 2
  have hw2 : 3000 * (4 * n + (n + 1) + (B + 1) + (n + 1 + m)) + 4404 ≤ 28404 * N2 := by omega
  have hw3 : n * (3000 * (4 * n + (n + 1) + (B + 1) + (n + 1 + m)) + 4404) ≤ 28404 * N3 := by
    calc _ ≤ N * (28404 * N2) := Nat.mul_le_mul hn hw2
      _ = 28404 * N3 := by rw [hN3]; ring
  have hw4 : n * (n * (3000 * (4 * n + (n + 1) + (B + 1) + (n + 1 + m)) + 4404) + (6 * n + 10)) ≤
      28420 * N4 := by
    have h6 : n * (3000 * (4 * n + (n + 1) + (B + 1) + (n + 1 + m)) + 4404) + (6 * n + 10) ≤
        28420 * N3 := by
      generalize n * (3000 * (4 * n + (n + 1) + (B + 1) + (n + 1 + m)) + 4404) = Y at hw3 ⊢
      omega
    calc _ ≤ N * (28420 * N3) := Nat.mul_le_mul hn h6
      _ = 28420 * N4 := by rw [hN4]; ring
  have hr : n * (760 * (n + n + 1) + 1101) ≤ 3381 * N2 := by
    calc _ ≤ N * (3381 * N) := Nat.mul_le_mul hn (by omega)
      _ = 3381 * N2 := by rw [hN2]; ring
  have he : E ≤ 545 * N3 := by
    calc E ≤ (n + 4 * m) * (26 * (n + 1 + m + (B + 1)) + 31) := hE
      _ ≤ (5 * N) * (109 * N2) := Nat.mul_le_mul (by omega) (by omega)
      _ = 545 * N3 := by rw [hN3]; ring
  rw [hp4]
  generalize n * (n * (3000 * (4 * n + (n + 1) + (B + 1) + (n + 1 + m)) + 4404) +
    (6 * n + 10)) = X1 at hw4 ⊢
  generalize n * (760 * (n + n + 1) + 1101) = X2 at hr ⊢
  generalize (n + k + m + 1) ^ 2 = X3 at hsq ⊢
  clear hE hB hN2 hN3 hN4 hp4 hw2 hw3
  omega

/-! ### The valid run -/

/-- From the compared parse of a valid input with `k ≤ n`, the machine writes the exact map. -/
private theorem valid_run (G : (s : CliquePrepare.K) → List (CliquePrepare.Γ s)) (k n : ℕ)
    (bits : List Bool) (hlen : bits.length = (pairs n).length) (hk : k ≤ n) (v : Bool) :
    ∃ w T, RunLe prog (40000 * (k + n + bits.length + 3) ^ 4)
      ⟨some (.count .scan), v, lay G bits.reverse k n 0 0 0 0 0 0 0 0 [] 0 []⟩
      ⟨some .done, w, T⟩ ∧ T (.code .O) = independentSetToPairedMinCut (encodeKG k n bits) := by
  have hm : bits.reverse.count true =
      ((pairs n).filter fun e => adjBits n bits e.1 e.2).length := by
    rw [List.count_reverse, Encoding.found_length n bits hlen]
  have hser := Serialization.valid_serialization k n bits hlen hk
  dsimp only at hser
  generalize hfound : ((pairs n).filter fun e => adjBits n bits e.1 e.2).length = m at hm hser
  obtain ⟨w₁, r₁⟩ := count_stage G bits.reverse k n 0 0 0 0 0 0 0 [] 0 [] v
  rw [hm] at r₁
  obtain ⟨w₂, r₂⟩ := params_stage G bits.reverse k n m 0 0 0 [] 0 [] w₁
  generalize hB : (n + 1) * m + (n - k) = B at r₂ hser
  obtain ⟨w₃, r₃⟩ := copies_stage G bits.reverse k n m (n + 1) B (B + 1) (n + 1 + m) 0 [] [] w₂
  obtain ⟨w₄, r₄⟩ := walk_stage G bits.reverse k n m (n + 1) B (B + 1) (n + 1 + m) (n + 1 + m)
    [] 1 [] w₃ (by rw [List.length_reverse, hlen])
  generalize hW : Walk.emitPrefix n (n + 1) (B + 1) n bits.reverse (n + 1 + m) [] = W at r₄ hser
  obtain ⟨w₅, r₅⟩ := rew_stage G [] k n m (n + 1) B (B + 1) (n + 1 + m) 0 W.1 W.2 [] w₄
  obtain ⟨w₆, r₆⟩ := codeB_stage G [] k n m (n + 1) B (B + 1) (n + 1 + m) 0 W.1 0
    (bitEncode (Rewards.rewards n n) ++ W.2) 1 [] w₅
  obtain ⟨w₇, r₇⟩ := edges_stage G [] k n m (n + 1) 0 (B + 1) (n + 1 + m) 0 W.1 0
    (bitEncode (Rewards.rewards n n) ++ W.2) 1 (Computability.encodeNat B ++ []) w₆
  obtain ⟨w₈, r₈⟩ := codeC_stage G [] k n m (n + 1) 0 (B + 1) (n + 1 + m) 0 W.1 0 [] 1
    (delimit (bitEncode (Rewards.rewards n n) ++ W.2) ++ (Computability.encodeNat B ++ [])) w₇
  have hchain := r₁.trans r₂ |>.trans r₃ |>.trans r₄ |>.trans r₅ |>.trans r₆ |>.trans r₇
    |>.trans r₈
  refine ⟨w₈, _, hchain.mono ?_, ?_⟩
  · have hE := stream_length_le n (B + 1) bits hlen (by omega)
    rw [hfound, hW] at hE
    have hmb : m ≤ bits.length := by
      rw [← hm, List.count_reverse]; exact List.count_le_length
    have hBle : B ≤ (n + 1) * m + n := by rw [← hB]; omega
    have := arith_bound (k + n + bits.length + 3) n k m bits.length B (n + 1 + m)
      (bitEncode (Rewards.rewards n n) ++ W.2).length (by omega) hmb hBle rfl hE
    rw [List.length_reverse]
    exact this
  · change delimit (Computability.encodeNat (n + 1 + m)) ++
      (delimit (bitEncode (Rewards.rewards n n) ++ W.2) ++ (Computability.encodeNat B ++ [])) = _
    rw [List.append_nil, hser]

/-! ### All inputs -/

/-- **Run of the paired-cut reduction machine.** From its start label, with the bits of `x` on the
parser's input stack and every other stack empty, the machine reaches its halting label within
`50000 (|x| + 1)^4` steps with `independentSetToPairedMinCut x` on its output stack. -/
theorem run (x : List Bool) (v : Bool) :
    ∃ w T, RunLe prog (50000 * (x.length + 1) ^ 4) ⟨some (.prep .rk), v, init x⟩
      ⟨some .done, w, T⟩ ∧ T (.code .O) = independentSetToPairedMinCut x := by
  obtain ⟨w₁, P₁, rp, hp⟩ := CliquePrepare.run x v
  obtain ⟨S₁, r₁, a₁, f₁⟩ := runLe_embed prepLabel prep_ok rp (agree_init x)
  have hO₁ : S₁ (.code .O) = [] := f₁ _ (fun s h => by cases h)
  have hpow : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : x.length + 1 ≤ (x.length + 1) ^ 4 := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  cases h : CliquePrepare.parse x with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, prepLabel] at r₁
    have r₂ := bad_run w₁ S₁
    refine ⟨w₁, _, (r₁.trans (r₂.le le_rfl)).mono ?_, ?_⟩
    · omega
    · rw [update_self, hO₁, List.append_nil, output_of_parse_none h]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain ⟨hd, hbits⟩ := mem_parse h
    obtain ⟨hk₁, hn₁, -, hm₁⟩ := hp k n bits h
    simp only [h, Option.isSome_some, ↓reduceIte, prepLabel] at r₁
    have hx : x = encodeKG k n bits := decodeKG_eq_some_iff.mp hd
    have hL : x.length = k + n + bits.length + 2 := by
      rw [hx]; simp [encodeKG]; omega
    have hS₁ : S₁ = lay P₁ bits.reverse k n 0 0 0 0 0 0 0 0 [] 0 [] := by
      apply eq_of_agree_frame a₁ f₁
      · intro s
        cases s
        case matrix => rw [hm₁]; exact (List.map_id _).symm
        case sizeK => rw [hk₁]; exact (List.map_id _).symm
        case n => rw [hn₁]; exact (List.map_id _).symm
        all_goals exact (List.map_id _).symm
      · intro j hj
        cases j with
        | prep s => exact absurd rfl (hj s)
        | _ => split_stacks <;> rfl
    rw [hS₁] at r₁
    have r₂ := cmp_stage P₁ bits.reverse k n 0 0 0 0 0 0 0 0 [] 0 [] w₁
    have hmin : 3 * min k n + 3 + (if k = n then 0 else 1) ≤ 3 * x.length + 4 := by
      have := Nat.min_le_left k n
      split <;> omega
    by_cases hkn : k ≤ n
    · have hc : cmpOut (compare k n) = .count .scan := by
        rcases Nat.lt_or_eq_of_le hkn with hlt | heq
        · rw [Nat.compare_eq_lt.mpr hlt]; rfl
        · rw [Nat.compare_eq_eq.mpr heq]; rfl
      rw [hc] at r₂
      obtain ⟨w, T, r₃, hT⟩ := valid_run P₁ k n bits hbits hkn false
      refine ⟨w, T, ((r₁.trans (r₂.le le_rfl)).trans r₃).mono ?_, ?_⟩
      · rw [show k + n + bits.length + 3 = x.length + 1 by omega]
        omega
      · rw [hT, hx]
    · have hc : cmpOut (compare k n) = .bad := by
        rw [Nat.compare_eq_gt.mpr (by omega)]; rfl
      rw [hc] at r₂
      have r₃ := bad_run false (lay P₁ bits.reverse k n 0 0 0 0 0 0 0 0 [] 0 [])
      refine ⟨false, _, ((r₁.trans (r₂.le le_rfl)).trans (r₃.le le_rfl)).mono ?_, ?_⟩
      · omega
      · rw [update_self, hx, independentSetToPairedMinCut_invalid k n bits (by omega)]
        rfl

/-! ### The host component -/

/-- The machine as a finite host component. -/
private noncomputable abbrev component : Host.Comp where
  K := K
  Γ := Γ
  finΓ j := by split_stacks <;> infer_instance
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

/-- The host's initial stacks are the machine's initial stacks. -/
private theorem host_init (x : List Bool) :
    update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id) = init x := by
  funext j
  cases j with
  | prep j => cases j <;> simp [init, CliquePrepare.init]
  | _ => rfl

/-- The machine's run in the form the reduction host takes. -/
private theorem host_run (x : List Bool) :
    ∃ v S', RunLe component.prog
      ((Polynomial.C 50000 * (Polynomial.X + 1) ^ 4).eval x.length)
      ⟨some (.prep .rk), false, update (fun j : K => ([] : List (Γ j))) (.prep .input)
        (x.map id)⟩ ⟨some .done, v, S'⟩ ∧
      S' (.code .O) = (independentSetToPairedMinCut x).map (Equiv.refl Bool).symm := by
  obtain ⟨w, S, h, ho⟩ := run x false
  refine ⟨w, S, ?_, ?_⟩
  · rw [host_init]
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h
  · rw [ho]
    exact (List.map_id _).symm

end CSLibExt.Complexity.NPComplete.PairedMinCut.Reduction

namespace CSLibExt.Complexity.NPComplete.PairedMinCut

open Cslib.Complexity Cslib.Complexity.Karp

/-- **The Independent Set to paired minimum cut map is polynomial-time.** The map that sends a
valid INDEPENDENT-SET input `1^k 0 1^n 0 bits` with `k ≤ n` to the canonical encoding of its
paired-cut instance, and every other bit string to the fixed rejected instance, is computable in
polynomial time for the canonical bitstring encodings. -/
theorem isPolyTime_independentSetToPairedMinCut : IsPolyTime independentSetToPairedMinCut :=
  Host.isPolyTime_reduction (c := Reduction.component) (cX := .prep .input) (cO := .code .O)
    (gX := id) (start := .prep .rk) (done := .done) (Equiv.refl Bool)
    independentSetToPairedMinCut (Polynomial.C 50000 * (Polynomial.X + 1) ^ 4) rfl
    Reduction.host_run

/-- **INDEPENDENT-SET reduces to minimum multiple s-t cut.** The map
`independentSetToPairedMinCut` is a polynomial-time many-one reduction from INDEPENDENT-SET to
minimum multiple s-t cut. -/
theorem indSetDec_polyManyOneRed_pairedMinCutDec : PolyManyOneRed indSetDec pairedMinCutDec :=
  ⟨independentSetToPairedMinCut, isPolyTime_independentSetToPairedMinCut,
    independentSetDec_eq_pairedMinCutDec⟩

/-- Minimum multiple s-t cut is NP-hard under canonical polynomial-time many-one reductions. -/
theorem pairedMinCut_npHard : Cslib.Complexity.NPHard pairedMinCutDec :=
  NPHard.of_polyManyOneRed indSetDec_npHard indSetDec_polyManyOneRed_pairedMinCutDec

end CSLibExt.Complexity.NPComplete.PairedMinCut
