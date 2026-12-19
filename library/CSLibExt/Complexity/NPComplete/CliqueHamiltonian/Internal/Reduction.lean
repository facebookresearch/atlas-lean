/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Prepare
public import CSLibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.JoinEdges

/-!
# Polynomial-time machine for the CLIQUE to CLIQUE-on-Hamiltonian-graphs reduction

Reuses `CliquePrepare`, `CliqueWalk` and `EmitEdge` from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness`, `UnaryNat`, `Copy` and
`Frame` from `CSLibExt.Computability.Complexity.PolynomialEncoding`, and
`CSLibExt.Computability.Complexity.Host`. The embedding wiring (`walkSlot`, `walkEmb`), numeric
serialization wrapper (`embed_num`), edge-list framing (`assemble_edges`), parse unpacking
(`mem_parse`) and list-encoding length bound (`encodeList_bound`) are adapted from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Reduction

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.SatVerifier (Sym)
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits)
open MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal
open MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct
  (joinEdgesPrefix joinEdges hamInst cliqueToHam)
open Computability (encodeNat)

/- Stacks: preparation, join-edge emitter, original-edge walker, binary Nat encoder, and scratch. -/
inductive K
  | prep (s : CliquePrepare.K)
  | join (s : JoinEdges.K)
  | walk (s : CliqueWalk.K)
  | code (s : EmitSS.K)
  | cmp1 | cmp2 | tmp | buffer
  deriving DecidableEq

instance instFintypeK : Fintype K where
  elems := {K.cmp1, .cmp2, .tmp, .buffer} ∪ Finset.univ.image K.prep ∪
    Finset.univ.image K.join ∪ Finset.univ.image K.walk ∪ Finset.univ.image K.code
  complete k := by cases k <;> simp

@[reducible] def Γ : K → Type
  | .prep k => CliquePrepare.Γ k
  | .join k => JoinEdges.Γ k
  | .walk k => CliqueWalk.Γ k
  | .code k => EmitSS.Γ k
  | .cmp1 | .cmp2 | .tmp => Sym
  | .buffer => Bool

/- The two numeric fields emitted right-to-left: raw `k + n + 3` and framed `2 * n + 3`. -/
inductive Phase | k | n
  deriving DecidableEq

instance instFintypePhase : Fintype Phase :=
  Fintype.ofList [.k, .n] (by intro p; cases p <;> decide)

inductive Lab
  | prep (l : CliquePrepare.Lab)
  | cmp | cmpR1 (o : Ordering) | cmpR2 (o : Ordering)
  | setup1 | setup2 | setup3
  | join (l : JoinEdges.Lab)
  | walk (l : CliqueWalk.Lab)
  | addKN | add3
  | code (p : Phase) (l : UnaryNat.Lab)
  | edges | unreverse | done
  deriving DecidableEq

def labEquiv :
    Lab ≃ Fin 9 ⊕ Ordering ⊕ Ordering ⊕ CliquePrepare.Lab ⊕ JoinEdges.Lab ⊕ CliqueWalk.Lab ⊕
      (Phase × UnaryNat.Lab) where
  toFun
    | .cmp => .inl 0
    | .setup1 => .inl 1
    | .setup2 => .inl 2
    | .setup3 => .inl 3
    | .addKN => .inl 4
    | .add3 => .inl 5
    | .edges => .inl 6
    | .unreverse => .inl 7
    | .done => .inl 8
    | .cmpR1 o => .inr (.inl o)
    | .cmpR2 o => .inr (.inr (.inl o))
    | .prep l => .inr (.inr (.inr (.inl l)))
    | .join l => .inr (.inr (.inr (.inr (.inl l))))
    | .walk l => .inr (.inr (.inr (.inr (.inr (.inl l)))))
    | .code p l => .inr (.inr (.inr (.inr (.inr (.inr (p, l))))))
  invFun
    | .inl ⟨0, _⟩ => .cmp
    | .inl ⟨1, _⟩ => .setup1
    | .inl ⟨2, _⟩ => .setup2
    | .inl ⟨3, _⟩ => .setup3
    | .inl ⟨4, _⟩ => .addKN
    | .inl ⟨5, _⟩ => .add3
    | .inl ⟨6, _⟩ => .edges
    | .inl ⟨7, _⟩ => .unreverse
    | .inl ⟨8, _⟩ => .done
    | .inr (.inl o) => .cmpR1 o
    | .inr (.inr (.inl o)) => .cmpR2 o
    | .inr (.inr (.inr (.inl l))) => .prep l
    | .inr (.inr (.inr (.inr (.inl l)))) => .join l
    | .inr (.inr (.inr (.inr (.inr (.inl l))))) => .walk l
    | .inr (.inr (.inr (.inr (.inr (.inr (p, l)))))) => .code p l
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | o | o | l | l | l | ⟨p, l⟩
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    all_goals rfl

instance instFintypeLab : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

def prepEmb : SEmb CliquePrepare.Γ Γ where
  e := K.prep
  inj _ _ h := K.prep.inj h
  ι _ := Equiv.refl _

/- `JoinEdges` shares the edge-list output stack with `CliqueWalk`. -/
def joinSlot : JoinEdges.K → K
  | .edge .output => .walk (.r (.edge .output))
  | k => .join k

def joinEmb : SEmb JoinEdges.Γ Γ where
  e := joinSlot
  inj a b h := by
    rcases a with _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | b <;>
      (try cases a) <;> (try cases b) <;> cases h <;> rfl
  ι k := by
    cases k with
    | edge k => cases k <;> exact Equiv.refl _
    | _ => exact Equiv.refl _

/- `CliqueWalk` reads the reversed adjacency bits and vertex count directly from `CliquePrepare`. -/
def walkSlot : CliqueWalk.K → K
  | .r .bits => .prep .matrix
  | .r .i => .prep .n
  | k => .walk k

def walkEmb : SEmb CliqueWalk.Γ Γ where
  e := walkSlot
  inj a b h := by
    rcases a with a | _ | _ <;> rcases b with b | _ | _ <;>
      (try cases a) <;> (try cases b) <;> cases h <;> rfl
  ι k := by
    cases k with
    | r k => cases k <;> exact Equiv.refl _
    | _ => exact Equiv.refl _

def source : Phase → K
  | .k => .prep .sizeK
  | .n => .walk .d

def codeSlot (p : Phase) : EmitSS.K → K
  | .A => source p
  | k => .code k

def codeEmb (p : Phase) : SEmb EmitSS.Γ Γ where
  e := codeSlot p
  inj a b h := by cases p <;> cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> cases p <;> exact Equiv.refl _

def framed : Phase → Bool
  | .k => false
  | .n => true

def prepLabel : CliquePrepare.Lab → Lab
  | .good => .cmp
  | .bad => .done
  | l => .prep l

def cmpOut : Ordering → Lab
  | .gt => .done
  | _ => .setup1

def joinLabel : JoinEdges.Lab → Lab
  | .done => .walk .head
  | l => .join l

def walkLabel : CliqueWalk.Lab → Lab
  | .done => .addKN
  | l => .walk l

def codeLabel (p : Phase) : UnaryNat.Lab → Lab
  | .done => match p with
    | .k => .edges
    | .n => .done
  | l => .code p l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .prep l => mapS prepEmb prepLabel (CliquePrepare.prog l)
  | .cmp => cmpStep (.prep .sizeK) (.prep .n) .cmp1 .cmp2 EmitSS.U EmitSS.U .cmp
      (.cmpR1 .lt) (.cmpR1 .eq) (.cmpR1 .gt)
  | .cmpR1 o => xfer .cmp1 [⟨.prep .sizeK, EmitSS.U⟩] (.cmpR1 o) (.cmpR2 o)
  | .cmpR2 o => xfer .cmp2 [⟨.prep .n, EmitSS.U⟩] (.cmpR2 o) (cmpOut o)
  | .setup1 => xfer (.prep .n) [⟨.join .v, EmitSS.U⟩, ⟨.join .rem, EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩]
      .setup1 .setup2
  | .setup2 => xfer .tmp [⟨.prep .n, EmitSS.U⟩, ⟨.join .v, EmitSS.U⟩] .setup2 .setup3
  | .setup3 =>
      .push (.join .v) (fun _ => EmitSS.U) <| .push (.join .v) (fun _ => EmitSS.U) <|
      .push (.join .v) (fun _ => EmitSS.U) <|
      .push (.join .rem) (fun _ => EmitSS.U) <| .push (.join .rem) (fun _ => EmitSS.U) <|
      .push (.join .rem) (fun _ => EmitSS.U) <| .goto fun _ => .join .outer
  | .join l => mapS joinEmb joinLabel (JoinEdges.prog l)
  | .walk l => mapS walkEmb walkLabel (CliqueWalk.prog l)
  | .addKN => xfer (.join .v) [⟨.prep .sizeK, EmitSS.U⟩, ⟨.walk .d, EmitSS.U⟩] .addKN .add3
  | .add3 =>
      .push (.prep .sizeK) (fun _ => EmitSS.U) <| .push (.prep .sizeK) (fun _ => EmitSS.U) <|
      .push (.prep .sizeK) (fun _ => EmitSS.U) <|
      .push (.walk .d) (fun _ => EmitSS.U) <| .push (.walk .d) (fun _ => EmitSS.U) <|
      .push (.walk .d) (fun _ => EmitSS.U) <| .goto fun _ => .code .k (.emit .hv)
  | .code p l => mapS (codeEmb p) (codeLabel p) (UnaryNat.prog (framed p) l)
  | .edges => emitFrame (.walk (.r (.edge .output))) .buffer some id .edges .unreverse
  | .unreverse => moveB .buffer (.code .O) some id .unreverse (.code .n (.emit .hv))
  | .done => .halt

private theorem prep_ok : Embeds prepEmb prepLabel CliquePrepare.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem join_ok : Embeds joinEmb joinLabel JoinEdges.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem walk_ok : Embeds walkEmb walkLabel CliqueWalk.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem code_ok (p : Phase) : Embeds (codeEmb p) (codeLabel p)
    (UnaryNat.prog (framed p)) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

def scratch (S : (k : K) → List (Γ k)) : Prop :=
  S (.code .X) = [] ∧ S (.code .H) = [] ∧ S (.code .T) = []

def payload (p : Phase) (n : ℕ) : List Bool :=
  if framed p then delimit (encodeNat n) else encodeNat n

private def localCode (p : Phase) (S : (k : K) → List (Γ k)) (j : EmitSS.K) :
    List (EmitSS.Γ j) := (S ((codeEmb p).e j)).map ((codeEmb p).ι j).symm

private theorem embed_num (p : Phase) (n : ℕ) (out : List Bool) (v : Bool)
    (S : (k : K) → List (Γ k)) (hn : localCode p S .A = cnt EmitSS.U n)
    (hs : scratch S) (ho : S (.code .O) = out) :
    ∃ w T, RunLe prog (710 * n + 306) ⟨some (.code p (.emit .hv)), v, S⟩
      ⟨some (codeLabel p .done), w, T⟩ ∧ T (.code .O) = payload p n ++ out ∧
      scratch T ∧ Frame (codeEmb p) S T := by
  have ha : Agree (codeEmb p) (localCode p S) S := by
    intro j
    simp [localCode, List.map_map, Function.comp_def]
  have hl (j : EmitSS.K) (hj : j ≠ .A) : localCode p S j = S (.code j) := by
    cases j <;> cases p <;> first | contradiction | exact List.map_id _
  have hh := (hl .H (by decide)).trans hs.2.1
  have ht := (hl .T (by decide)).trans hs.2.2
  have hx := (hl .X (by decide)).trans hs.1
  have hos := (hl .O (by decide)).trans ho
  have hraw : ∃ w U, RunLe (UnaryNat.prog (framed p)) (710 * n + 306)
      ⟨some (.emit .hv), v, localCode p S⟩ ⟨some .done, w, U⟩ ∧
      U .O = payload p n ++ out ∧ U .X = [] ∧ U .H = [] ∧ U .T = [] := by
    cases p with
    | k =>
      obtain ⟨w, U, hr, huo, -, huh, hut, hux, -⟩ :=
        UnaryNat.run_raw n out v _ hn hh ht hos hx
      exact ⟨w, U, hr, huo, hux, huh, hut⟩
    | n =>
      obtain ⟨U, hr, huo, -, huh, hut, hf⟩ := UnaryNat.run_framed n out v _ hn hh ht hos
      exact ⟨false, U, hr.mono (by omega), huo,
        (hf .X (by decide) (by decide) (by decide) (by decide)).trans hx, huh, hut⟩
  obtain ⟨w, U, hr, huo, hux, huh, hut⟩ := hraw
  obtain ⟨T, hrun, hac, hf⟩ := runLe_embed (codeLabel p) (code_ok p) hr ha
  have hout (j : EmitSS.K) (hj : j ≠ .A) : T (.code j) = U j := by
    have ha' := hac j
    cases j <;> cases p <;> first | contradiction | exact ha'.trans (List.map_id _)
  exact ⟨w, T, hrun, (hout .O (by decide)).trans huo,
    ⟨(hout .X (by decide)).trans hux, (hout .H (by decide)).trans huh,
      (hout .T (by decide)).trans hut⟩, hf⟩

private theorem assemble_edges (es out : List Bool) (v : Bool) (S : (k : K) → List (Γ k))
    (he : S (.walk (.r (.edge .output))) = es) (ho : S (.code .O) = out)
    (hb : S .buffer = []) :
    ∃ w T, RunLe prog (3 * es.length + 3) ⟨some .edges, v, S⟩
      ⟨some (.code .n (.emit .hv)), w, T⟩ ∧ T (.code .O) = delimit es ++ out ∧
      ∀ j, j ≠ .walk (.r (.edge .output)) → j ≠ .buffer → j ≠ .code .O → T j = S j := by
  obtain ⟨U, h₁, -, hu, hf⟩ := emitFrame_run (M := prog) (self := .edges) (next := .unreverse)
    rfl (by decide) id (fun _ => rfl) es [] v S rfl (by simpa using he)
  have hu' : U .buffer = (delimit es).reverse := by simpa [hb] using hu
  obtain ⟨w, T, h₂, -, ht, hTf⟩ := moveB_run (M := prog) (self := .unreverse)
    (next := .code .n (.emit .hv)) rfl (by decide) (delimit es).reverse (delimit es).reverse []
    false U (by simpa using hu') rfl rfl
  refine ⟨w, T, (h₁.trans h₂).le ?_, ?_, fun j hj₁ hj₂ hj₃ => ?_⟩
  · rw [List.length_reverse, length_delimit]; omega
  · rw [ht, hf _ (by decide) (by decide), ho]
    simp
  · rw [hTf j hj₂ hj₃, hf j hj₁ hj₂]

private theorem join_excludes {j : K} (ho : K.walk (.r (.edge .output)) ≠ j)
    (hj : ∀ w, K.join w ≠ j) (w : JoinEdges.K) : joinSlot w ≠ j := by
  cases w with
  | edge e => cases e <;> first | exact ho | exact hj _
  | v | rem | u | temp => exact hj _

private theorem walk_excludes {j : K} (hm : K.prep .matrix ≠ j) (hn : K.prep .n ≠ j)
    (hw : ∀ w, K.walk w ≠ j) (w : CliqueWalk.K) : walkSlot w ≠ j := by
  cases w with
  | r r => cases r <;> first | exact hm | exact hn | exact hw _
  | d | temp => exact hw _

private theorem setup_run (n : ℕ) (v : Bool) (S : (k : K) → List (Γ k))
    (hn : S (.prep .n) = cnt EmitSS.U n) (hv : S (.join .v) = [])
    (hrem : S (.join .rem) = []) (htmp : S .tmp = []) :
    ∃ T, Run prog (2 * n + 3) ⟨some .setup1, v, S⟩ ⟨some (.join .outer), false, T⟩ ∧
      T (.prep .n) = cnt EmitSS.U n ∧
      T (.join .v) = cnt EmitSS.U (n + (n + 3)) ∧
      T (.join .rem) = cnt EmitSS.U (n + 3) ∧
      T .tmp = [] ∧
      ∀ j, j ≠ .prep .n → j ≠ .join .v → j ≠ .join .rem → j ≠ .tmp → T j = S j := by
  have hp1 : ([⟨K.join .v, EmitSS.U⟩, ⟨K.join .rem, EmitSS.U⟩, ⟨K.tmp, EmitSS.U⟩] :
      List (Σ k, Γ k)).NodupKeys := by simp [List.NodupKeys]
  have hk1 : K.prep .n ∉ ([⟨K.join .v, EmitSS.U⟩, ⟨K.join .rem, EmitSS.U⟩, ⟨K.tmp, EmitSS.U⟩] :
      List (Σ k, Γ k)).keys := by decide
  have r₁ := xfer_run (M := prog) (self := .setup1) (next := .setup2) rfl hp1 hk1 EmitSS.U n v S hn
  set S₁ := addU [⟨K.join .v, EmitSS.U⟩, ⟨K.join .rem, EmitSS.U⟩, ⟨K.tmp, EmitSS.U⟩] n
    (update S (.prep .n) []) with hS₁
  have hS₁_tmp : S₁ .tmp = cnt EmitSS.U n := by
    simp [hS₁, addU, htmp]
  have hp2 : ([⟨K.prep .n, EmitSS.U⟩, ⟨K.join .v, EmitSS.U⟩] :
      List (Σ k, Γ k)).NodupKeys := by simp [List.NodupKeys]
  have hk2 : K.tmp ∉ ([⟨K.prep .n, EmitSS.U⟩, ⟨K.join .v, EmitSS.U⟩] :
      List (Σ k, Γ k)).keys := by decide
  have r₂ := xfer_run (M := prog) (self := .setup2) (next := .setup3) rfl hp2 hk2 EmitSS.U n
    false S₁ hS₁_tmp
  set S₂ := addU [⟨K.prep .n, EmitSS.U⟩, ⟨K.join .v, EmitSS.U⟩] n (update S₁ .tmp []) with hS₂
  have hS₂_n : S₂ (.prep .n) = cnt EmitSS.U n := by
    simp [hS₂, hS₁, addU]
  have hS₂_v : S₂ (.join .v) = cnt EmitSS.U (n + n) := by
    simp [hS₂, hS₁, addU, hv]
  have hS₂_rem : S₂ (.join .rem) = cnt EmitSS.U n := by
    simp [hS₂, hS₁, addU, hrem]
  have hS₂_tmp : S₂ .tmp = [] := by
    simp [hS₂, addU]
  have hS₂_other (j : K) (h1 : j ≠ .prep .n) (h2 : j ≠ .join .v) (h3 : j ≠ .join .rem)
      (h4 : j ≠ .tmp) : S₂ j = S j := by
    rw [hS₂, addU_of_not_mem (by simp [List.keys, h1, h2]), update_of_ne h4,
      hS₁, addU_of_not_mem (by simp [List.keys, h2, h3, h4]), update_of_ne h1]
  let T := update (update S₂ (.join .v) (cnt EmitSS.U (n + (n + 3))))
    (.join .rem) (cnt EmitSS.U (n + 3))
  have r₃ : Run prog 1 ⟨some .setup3, false, S₂⟩ ⟨some (.join .outer), false, T⟩ := by
    apply Run.single
    have hEq : n + (n + 3) = n + n + 3 := by omega
    simp only [prog, TM2.stepAux, update_self, update_idem,
      update_of_ne (show K.join .rem ≠ K.join .v by decide),
      T, hS₂_v, hS₂_rem, hEq, cnt_succ]
  refine ⟨T, ((r₁.trans r₂).trans r₃).of_eq (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · simp [T, hS₂_n]
  · simp [T]
  · simp [T]
  · simp [T, hS₂_tmp]
  · intro j h1 h2 h3 h4
    simp [T, h2, h3, hS₂_other j h1 h2 h3 h4]

private theorem add_out_run (k n : ℕ) (v : Bool) (S : (k : K) → List (Γ k))
    (hjv : S (.join .v) = cnt EmitSS.U n) (hk : S (.prep .sizeK) = cnt EmitSS.U k)
    (hd : S (.walk .d) = cnt EmitSS.U n) :
    ∃ T, Run prog (n + 2) ⟨some .addKN, v, S⟩ ⟨some (.code .k (.emit .hv)), false, T⟩ ∧
      T (.prep .sizeK) = cnt EmitSS.U (k + n + 3) ∧
      T (.walk .d) = cnt EmitSS.U (2 * n + 3) ∧
      ∀ j, j ≠ .join .v → j ≠ .prep .sizeK → j ≠ .walk .d → T j = S j := by
  have hp : ([⟨K.prep .sizeK, EmitSS.U⟩, ⟨K.walk .d, EmitSS.U⟩] :
      List (Σ k, Γ k)).NodupKeys := by simp [List.NodupKeys]
  have hmem : K.join .v ∉ ([⟨K.prep .sizeK, EmitSS.U⟩, ⟨K.walk .d, EmitSS.U⟩] :
      List (Σ k, Γ k)).keys := by decide
  have r₁ := xfer_run (M := prog) (self := .addKN) (next := .add3) rfl hp hmem EmitSS.U n v S hjv
  set S₁ := addU [⟨K.prep .sizeK, EmitSS.U⟩, ⟨K.walk .d, EmitSS.U⟩] n
    (update S (.join .v) []) with hS₁
  have hS₁_k : S₁ (.prep .sizeK) = cnt EmitSS.U (n + k) := by
    simp [hS₁, addU, hk]
  have hS₁_d : S₁ (.walk .d) = cnt EmitSS.U (n + n) := by
    simp [hS₁, addU, hd]
  have hS₁_other (j : K) (h1 : j ≠ .join .v) (h2 : j ≠ .prep .sizeK) (h3 : j ≠ .walk .d) :
      S₁ j = S j := by
    rw [hS₁, addU_of_not_mem (by simp [List.keys, h2, h3]), update_of_ne h1]
  let T := update (update S₁ (.prep .sizeK) (cnt EmitSS.U (k + n + 3)))
    (.walk .d) (cnt EmitSS.U (2 * n + 3))
  have r₂ : Run prog 1 ⟨some .add3, false, S₁⟩ ⟨some (.code .k (.emit .hv)), false, T⟩ := by
    apply Run.single
    have hEqK : k + n + 3 = n + k + 3 := by omega
    have hEqD : 2 * n + 3 = n + n + 3 := by omega
    simp only [prog, TM2.stepAux, update_self, update_idem,
      update_of_ne (show K.walk .d ≠ K.prep .sizeK by decide),
      T, hS₁_k, hS₁_d, hEqK, hEqD, cnt_succ]
  refine ⟨T, (r₁.trans r₂).of_eq (by omega), ?_, ?_, ?_⟩
  · simp [T]
  · simp [T]
  · intro j h1 h2 h3
    simp [T, h2, h3, hS₁_other j h1 h2 h3]

private theorem encodeList_bound (m : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 ≤ m ∧ e.2 ≤ m) :
    (bitEncode es).length ≤ es.length * (6 * m + 3) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have he := h e (by simp)
    have h₁ : (bitEncode e.1).length ≤ m := (EmitSS.encodeNat_length_le e.1).trans he.1
    have h₂ : (bitEncode e.2).length ≤ m := (EmitSS.encodeNat_length_le e.2).trans he.2
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change (delimit (bitEncode e) ++ bitEncode es).length ≤ _
    rw [List.length_cons, Nat.succ_mul, List.length_append, length_delimit]
    change 2 * (delimit (bitEncode e.1) ++ bitEncode e.2).length + 1 + _ ≤ _
    rw [List.length_append, length_delimit]
    omega

private theorem joinEdges_length_le (n : ℕ) :
    (joinEdges n).length ≤ (n + 3) * (2 * n + 3) := by
  unfold joinEdges joinEdgesPrefix
  rw [List.length_flatMap]
  calc
    ((List.range (n + 3)).map fun t => ((List.range (n + t)).map (·, n + t)).length).sum
      ≤ ((List.range (n + 3)).map fun _ => 2 * n + 3).sum := by
        apply List.sum_le_sum
        intro t ht
        simp only [List.mem_range] at ht
        simp only [List.length_map, List.length_range]
        omega
    _ = (n + 3) * (2 * n + 3) := by simp

private theorem total_edgeLength_bound (n : ℕ) (bits : List Bool) :
    (bitEncode (edgesOfBits n bits ++ joinEdges n)).length ≤
      (bits.length + (n + 3) * (2 * n + 3)) * (6 * (2 * n + 3) + 3) := by
  have hlen : (edgesOfBits n bits ++ joinEdges n).length ≤
      bits.length + (n + 3) * (2 * n + 3) := by
    rw [List.length_append]
    have h1 : (edgesOfBits n bits).length ≤ bits.length := by
      unfold edgesOfBits markedEdges
      exact (List.length_filterMap_le _ _).trans (by simp)
    exact Nat.add_le_add h1 (joinEdges_length_le n)
  refine (encodeList_bound (2 * n + 3) _ ?_).trans (Nat.mul_le_mul_right _ hlen)
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨⟨p, b⟩, hz, hf⟩ := List.mem_filterMap.mp h
    cases b with
    | false => cases hf
    | true =>
      obtain rfl : p = e := Option.some.inj hf
      obtain ⟨u, v⟩ := p
      obtain ⟨hu, hv⟩ := mem_pairs.mp (List.of_mem_zip hz).1
      exact ⟨by omega, by omega⟩
  · obtain ⟨u, v⟩ := e
    simp only [joinEdges, joinEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq] at h
    obtain ⟨t, ht, w, hw, rfl, rfl⟩ := h
    exact ⟨by omega, by omega⟩

private theorem mem_parse {x bits : List Bool} {k n : ℕ}
    (h : CliquePrepare.parse x = some (k, n, bits)) :
    decodeKG x = some (k, n, bits) ∧ bits.length = (pairs n).length := by
  unfold CliquePrepare.parse at h
  exact (Option.filter_eq_some_iff.mp h).imp_right (by simp)

def init (x : List Bool) : (k : K) → List (Γ k)
  | .prep p => CliquePrepare.init x p
  | _ => []

private theorem bounded_total (x : List Bool) (v : Bool) :
    ∃ w T, RunLe prog (60000 * (x.length + 1) ^ 3)
      ⟨some (.prep .rk), v, init x⟩ ⟨some .done, w, T⟩ ∧ T (.code .O) = cliqueToHam x := by
  let L := x.length
  obtain ⟨w₁, P, rp, hp⟩ := CliquePrepare.run x v
  obtain ⟨S₁, r₁, a₁, f₁⟩ := runLe_embed prepLabel prep_ok rp (S' := init x) (by
    intro k; exact (List.map_id _).symm)
  cases h : CliquePrepare.parse x with
  | none =>
    have hOut : cliqueToHam x = [] := by
      unfold CliquePrepare.parse at h
      unfold cliqueToHam
      cases hc : decodeKG x with
      | none => rfl
      | some q =>
        obtain ⟨k, n, bits⟩ := q
        by_cases hh : bits.length = (pairs n).length
        · simp [hc, hh] at h
        · simp [hh]
    simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, prepLabel] at r₁
    have hpows : (L + 1) ^ 2 ≤ (L + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have hb := Nat.mul_le_mul (show 20 ≤ 60000 by decide) hpows
    refine ⟨w₁, S₁, r₁.mono hb, ?_⟩
    rw [f₁ _ (by intro j; simp [prepEmb]), hOut]
    rfl
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain ⟨hd, hbits⟩ := mem_parse h
    have hx := decodeKG_eq_some_iff.mp hd
    have hlen : L = k + n + bits.length + 2 := by
      dsimp [L]
      rw [hx]
      simp [encodeKG]
      omega
    have hk : k ≤ L := by omega
    have hn : n ≤ L := by omega
    have hbl : bits.length ≤ L := by omega
    have ha (j : CliquePrepare.K) : S₁ (.prep j) = P j := (a₁ j).trans (List.map_id _)
    have hf (j : K) (hj : ∀ a, K.prep a ≠ j) : S₁ j = init x j := f₁ j hj
    obtain ⟨hk₁, hn₁, -, hb₁⟩ := hp k n bits h
    simp only [h, Option.isSome_some, ↓reduceIte, prepLabel] at r₁
    have hcmp := cmp_run (M := prog) (self := .cmp) (r := Lab.cmpR1) (rB := Lab.cmpR2)
      (out := cmpOut) rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) k n w₁ S₁ ((ha _).trans hk₁) ((ha _).trans hn₁)
      (hf .cmp1 (by intro a; simp)) (hf .cmp2 (by intro a; simp))
    by_cases hkn : k ≤ n
    · have hcmpOut : cmpOut (compare k n) = .setup1 := by
        rcases lt_or_eq_of_le hkn with hlt | rfl
        · rw [Nat.compare_eq_lt.mpr hlt]; rfl
        · rw [Nat.compare_eq_eq.mpr rfl]; rfl
      rw [hcmpOut] at hcmp
      obtain ⟨S₂, r₂, h₂n, h₂v, h₂rem, -, h₂f⟩ := setup_run n false S₁ ((ha _).trans hn₁)
        (hf (.join .v) (by intro a; simp)) (hf (.join .rem) (by intro a; simp))
        (hf .tmp (by intro a; simp))
      obtain ⟨w₃, rw₃⟩ := JoinEdges.run n (n + 3) [] false
      have hJ0 : Agree joinEmb (JoinEdges.st (n + (n + 3)) (n + 3) 0 []) S₂ := by
        intro slot
        cases slot with
        | v => exact h₂v.trans (List.map_id _).symm
        | rem => exact h₂rem.trans (List.map_id _).symm
        | u | temp =>
          rw [h₂f _ (by decide) (by decide) (by decide) (by decide),
            hf _ (by intro a; simp [joinEmb, joinSlot])]
          rfl
        | edge e =>
          cases e with
          | output =>
            rw [h₂f _ (by decide) (by decide) (by decide) (by decide),
              hf _ (by intro a; simp [joinEmb, joinSlot])]
            rfl
          | second | buffer =>
            rw [h₂f _ (by decide) (by decide) (by decide) (by decide),
              hf _ (by intro a; simp [joinEmb, joinSlot])]
            rfl
          | «local» l =>
            have hv' := (h₂f (K.join (.edge (.local l))) (by simp) (by simp) (by simp)
              (by simp)).trans (hf _ (by intro a; simp))
            cases l <;> exact hv'
      obtain ⟨S₃, r₃, a₃, f₃⟩ := runLe_embed joinLabel join_ok rw₃ hJ0
      have hJ (j : K) (hj : ∀ a, joinSlot a ≠ j) : S₃ j = S₂ j := f₃ j hj
      have h₃out : S₃ (.walk (.r (.edge .output))) = bitEncode (joinEdges n) := by
        have he : S₃ (.walk (.r (.edge .output))) = bitEncode (joinEdgesPrefix n (n + 3)) ++ [] :=
          (a₃ (.edge .output)).trans (List.map_id _)
        simpa only [List.append_nil, joinEdges] using he
      have h₃jv : S₃ (.join .v) = cnt EmitSS.U n := (a₃ .v).trans (List.map_id _)
      have h₃n : S₃ (.prep .n) = cnt EmitSS.U n :=
        (hJ _ (join_excludes (by decide) (by intro w; simp))).trans h₂n
      have h₃bits : S₃ (.prep .matrix) = bits.reverse :=
        (hJ _ (join_excludes (by decide) (by intro w; simp))).trans
          ((h₂f _ (by decide) (by decide) (by decide) (by decide)).trans ((ha _).trans hb₁))
      have h₃k : S₃ (.prep .sizeK) = cnt EmitSS.U k :=
        (hJ _ (join_excludes (by decide) (by intro w; simp))).trans
          ((h₂f _ (by decide) (by decide) (by decide) (by decide)).trans ((ha _).trans hk₁))
      have hrev : bits.reverse.length = (CliqueWalk.revPairsPrefix n n).length := by
        simpa [CliqueWalk.revPairs_eq] using hbits
      obtain ⟨w₄, rw₄⟩ := CliqueWalk.run n n le_rfl bits.reverse (bitEncode (joinEdges n)) w₃ hrev
      have hW0 : Agree walkEmb
          (CliqueWalk.st bits.reverse n 0 0 (n - n) (bitEncode (joinEdges n))) S₃ := by
        intro slot
        cases slot with
        | r slot =>
          cases slot with
          | bits => exact h₃bits.trans (List.map_id _).symm
          | i => exact h₃n.trans (List.map_id _).symm
          | j | left | temp =>
            rw [hJ _ (join_excludes (by decide) (by intro w; simp [walkEmb, walkSlot])),
              h₂f _ (by decide) (by decide) (by decide) (by decide),
              hf _ (by intro a; simp [walkEmb, walkSlot])]
            rfl
          | edge e =>
            cases e with
            | output => exact h₃out.trans (List.map_id _).symm
            | second | buffer =>
              rw [hJ _ (join_excludes (by decide) (by intro w; simp [walkEmb, walkSlot])),
                h₂f _ (by decide) (by decide) (by decide) (by decide),
                hf _ (by intro a; simp [walkEmb, walkSlot])]
              rfl
            | «local» l =>
              have hv' := (hJ (K.walk (.r (.edge (.local l))))
                (join_excludes (by simp) (by intro w; simp))).trans
                ((h₂f _ (by simp) (by simp) (by simp) (by simp)).trans
                  (hf _ (by intro a; simp)))
              cases l <;> exact hv'
        | d =>
          rw [Nat.sub_self, hJ _ (join_excludes (by decide) (by intro w; simp [walkEmb, walkSlot])),
            h₂f _ (by decide) (by decide) (by decide) (by decide),
            hf _ (by intro a; simp [walkEmb, walkSlot])]
          rfl
        | temp =>
          rw [hJ _ (join_excludes (by decide) (by intro w; simp [walkEmb, walkSlot])),
            h₂f _ (by decide) (by decide) (by decide) (by decide),
            hf _ (by intro a; simp [walkEmb, walkSlot])]
          rfl
      obtain ⟨S₄, r₄, a₄, f₄⟩ := runLe_embed walkLabel walk_ok rw₄ hW0
      have hW (j : K) (hj : ∀ a, walkSlot a ≠ j) : S₄ j = S₃ j := f₄ j hj
      let ed := bitEncode (edgesOfBits n bits ++ joinEdges n)
      have h₄E : S₄ (.walk (.r (.edge .output))) = ed := by
        have he := (a₄ (.r (.edge .output))).trans (List.map_id _)
        change S₄ (.walk (.r (.edge .output))) =
          CliqueWalk.emitPrefix n n bits.reverse (bitEncode (joinEdges n)) at he
        rw [CliqueWalk.emitPrefix_eq n bits (bitEncode (joinEdges n)) hbits,
          ← JoinEdges.bitEncode_list_append] at he
        exact he
      have h₄d : S₄ (.walk .d) = cnt EmitSS.U n := (a₄ .d).trans (List.map_id _)
      have h₄jv : S₄ (.join .v) = cnt EmitSS.U n :=
        (hW _ (walk_excludes (by decide) (by decide) (by intro w; simp))).trans h₃jv
      have h₄k : S₄ (.prep .sizeK) = cnt EmitSS.U k :=
        (hW _ (walk_excludes (by decide) (by decide) (by intro w; simp))).trans h₃k
      have h₄code (j : EmitSS.K) : S₄ (.code j) = [] := by
        rw [hW _ (walk_excludes (by simp) (by simp) (by intro w; simp)),
          hJ _ (join_excludes (by simp) (by intro w; simp)),
          h₂f _ (by simp) (by simp) (by simp) (by simp),
          hf _ (by intro a; simp)]
        rfl
      have h₄buf : S₄ .buffer = [] := by
        rw [hW _ (walk_excludes (by decide) (by decide) (by intro w; simp)),
          hJ _ (join_excludes (by decide) (by intro w; simp)),
          h₂f _ (by decide) (by decide) (by decide) (by decide),
          hf _ (by intro a; simp)]
        rfl
      obtain ⟨S₅, r₅, h₅k, h₅d, h₅f⟩ := add_out_run k n w₄ S₄ h₄jv h₄k h₄d
      have h₅E : S₅ (.walk (.r (.edge .output))) = ed :=
        (h₅f _ (by decide) (by decide) (by decide)).trans h₄E
      have h₅buf : S₅ .buffer = [] :=
        (h₅f _ (by decide) (by decide) (by decide)).trans h₄buf
      have h₅code (j : EmitSS.K) : S₅ (.code j) = [] :=
        (h₅f _ (by simp) (by simp) (by simp)).trans (h₄code j)
      obtain ⟨w₆, S₆, r₆, o₆, s₆, f₆⟩ := embed_num .k (k + n + 3) [] false S₅
        ((List.map_id _).trans h₅k) ⟨h₅code _, h₅code _, h₅code _⟩ (h₅code _)
      have ok₆ : S₆ (.code .O) = encodeNat (k + n + 3) := by
        simpa [payload, framed] using o₆
      have h₆E : S₆ (.walk (.r (.edge .output))) = ed :=
        (f₆ _ (by intro a; cases a <;> decide)).trans h₅E
      have h₆buf : S₆ .buffer = [] :=
        (f₆ _ (by intro a; cases a <;> decide)).trans h₅buf
      have h₆d : S₆ (.walk .d) = cnt EmitSS.U (2 * n + 3) :=
        (f₆ _ (by intro a; cases a <;> decide)).trans h₅d
      obtain ⟨w₇, S₇, r₇, o₇, f₇⟩ := assemble_edges ed (encodeNat (k + n + 3)) w₆ S₆ h₆E ok₆ h₆buf
      have hs₇ : scratch S₇ :=
        ⟨(f₇ _ (by decide) (by decide) (by decide)).trans s₆.1,
         (f₇ _ (by decide) (by decide) (by decide)).trans s₆.2.1,
         (f₇ _ (by decide) (by decide) (by decide)).trans s₆.2.2⟩
      have h₇d : S₇ (.walk .d) = cnt EmitSS.U (2 * n + 3) :=
        (f₇ _ (by decide) (by decide) (by decide)).trans h₆d
      obtain ⟨w, T, r₈, o₈, -, -⟩ := embed_num .n (2 * n + 3) _ w₇ S₇
        ((List.map_id _).trans h₇d) hs₇ o₇
      refine ⟨w, T, (((((((r₁.trans (hcmp.le le_rfl)).trans (r₂.le le_rfl)).trans r₃).trans
        r₄).trans (r₅.le le_rfl)).trans r₆).trans r₇).trans r₈ |>.mono ?_, ?_⟩
      · have hmin : min k n ≤ L := (Nat.min_le_left k n).trans hk
        have hif : (if k = n then 0 else 1) ≤ 1 := by split_ifs <;> omega
        have hlenE : ed.length ≤ (L + (L + 3) * (2 * L + 3)) * (6 * (2 * L + 3) + 3) :=
          (total_edgeLength_bound n bits).trans (by gcongr)
        have hjoin : (n + 3) * ((n + (n + 3)) * (716 * (2 * (n + (n + 3))) + 623) + 5) + 1 ≤
            (L + 3) * ((2 * L + 3) * (716 * (2 * (2 * L + 3)) + 623) + 5) + 1 := by
          have h1 : n + (n + 3) ≤ 2 * L + 3 := by omega
          gcongr
        have hwalk : n * (n * (1432 * n + 623) + (6 * n + 10)) + 1 ≤
            L * (L * (1432 * L + 623) + (6 * L + 10)) + 1 := by gcongr
        have hcube : L * (L * (1432 * L + 623) + (6 * L + 10)) + 1 ≤ 1500 * (L + 1) ^ 3 := by
          nlinarith [sq_nonneg L]
        have hjoin' : (L + 3) * ((2 * L + 3) * (716 * (2 * (2 * L + 3)) + 623) + 5) + 1 ≤
            48000 * (L + 1) ^ 3 := by
          nlinarith [sq_nonneg L]
        have hed' : 3 * ((L + (L + 3) * (2 * L + 3)) * (6 * (2 * L + 3) + 3)) + 3 ≤
            2000 * (L + 1) ^ 3 := by
          nlinarith [sq_nonneg L]
        have hrest : 20 * (L + 1) ^ 2 + (3 * L + 4) + (2 * L + 3) + (L + 2) +
            (710 * (2 * L + 3) + 306) + (710 * (2 * L + 3) + 306) ≤ 8500 * (L + 1) ^ 3 := by
          nlinarith [sq_nonneg L]
        change (20 * (L + 1) ^ 2 + (3 * min k n + 3 + (if k = n then 0 else 1)) +
          (2 * n + 3) + ((n + 3) * ((n + (n + 3)) * (716 * (2 * (n + (n + 3))) + 623) + 5) + 1) +
          (n * (n * (1432 * n + 623) + (6 * n + 10)) + 1) + (n + 2) + (710 * (k + n + 3) + 306) +
          (3 * ed.length + 3) + (710 * (2 * n + 3) + 306)) ≤ 60000 * (L + 1) ^ 3
        linarith
      · rw [cliqueToHam, hd]
        simp only [hbits, hkn, and_self, ↓reduceIte]
        change T (.code .O) = delimit (encodeNat (2 * n + 3)) ++
          (delimit ed ++ encodeNat (k + n + 3))
        exact o₈
    · have hgt : n < k := by omega
      have hcmpOut : cmpOut (compare k n) = .done := by
        rw [Nat.compare_eq_gt.mpr hgt]; rfl
      rw [hcmpOut] at hcmp
      have hmin : min k n ≤ L := (Nat.min_le_left k n).trans hk
      have hif : (if k = n then 0 else 1) ≤ 1 := by split_ifs <;> omega
      refine ⟨false, S₁, (r₁.trans (hcmp.le le_rfl)).mono ?_, ?_⟩
      · nlinarith [sq_nonneg L]
      · rw [hf _ (by intro a; simp), cliqueToHam, hd]
        simp only [hbits, hkn, and_false, ↓reduceIte]
        rfl

theorem isPolyTime_cliqueToHam : IsPolyTime cliqueToHam := by
  let c : Host.Comp := {
    K := K
    Γ := Γ
    finΓ := fun j => by
      rcases j with p | j | w | a | _ | _ | _ | _
      · cases p <;> infer_instance
      · cases j with
        | edge e => cases e with | «local» l => cases l <;> infer_instance | _ => infer_instance
        | _ => infer_instance
      · cases w with
        | r r =>
          cases r with
          | edge e => cases e with | «local» l => cases l <;> infer_instance | _ => infer_instance
          | _ => infer_instance
        | _ => infer_instance
      · cases a <;> infer_instance
      · infer_instance
      · infer_instance
      · infer_instance
      · infer_instance
    L := Lab
    prog := prog
    ks := Finset.univ.toList
    ks_nodup := Finset.nodup_toList _
    mem_ks := by simp }
  refine Host.isPolyTime_reduction (c := c) (cX := .prep .input) (cO := .code .O)
    (gX := id) (start := .prep .rk) (done := .done) (Equiv.refl Bool)
    cliqueToHam (Polynomial.C 60000 * (Polynomial.X + 1) ^ 3) rfl ?_
  intro x
  obtain ⟨w, S, h, ho⟩ := bounded_total x false
  have hin : update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id) = init x := by
    funext j
    cases j with
    | prep j => cases j <;> simp [init, CliquePrepare.init]
    | _ => rfl
  change ∃ w S, RunLe prog ((Polynomial.C (60000 : ℕ) * (Polynomial.X + 1) ^ 3).eval x.length)
    ⟨some (.prep .rk), false, update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id)⟩
    ⟨some .done, w, S⟩ ∧ S (.code .O) = (cliqueToHam x).map (Equiv.refl Bool).symm
  rw [hin]
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    using (⟨w, S, h, ho⟩ : ∃ w S, RunLe prog (60000 * (x.length + 1) ^ 3)
      ⟨some (.prep .rk), false, init x⟩ ⟨some .done, w, S⟩ ∧ S (.code .O) = cliqueToHam x)

end MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Reduction
