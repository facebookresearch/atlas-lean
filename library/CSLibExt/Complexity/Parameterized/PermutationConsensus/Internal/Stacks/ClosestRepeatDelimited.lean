/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Build a canonical list of identical slot markers -/

namespace Cslib.Complexity.PolynomialEncoding.RepeatDelimited

open Function _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding

inductive K | piece | count | fuel | decoded | rev | output | temp
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.piece,.count,.fuel,.decoded,.rev,.output,.temp]
  (by intro k; cases k <;> decide)

inductive Lab | copyFuel | restoreFuel | test | copyPiece | restorePiece | emit | flush | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList
  [.copyFuel,.restoreFuel,.test,.copyPiece,.restorePiece,.emit,.flush,.done]
  (by intro l; cases l <;> decide)

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copyFuel => moveB .count .temp some id .copyFuel .restoreFuel
  | .restoreFuel => splitB .temp .count .fuel some id id .restoreFuel .test
  | .test => .peek .fuel (fun _ z => z.isSome) <| .branch id
      (.pop .fuel (fun v _ => v) (.goto fun _ => .copyPiece)) (.goto fun _ => .flush)
  | .copyPiece => moveB .piece .temp some id .copyPiece .restorePiece
  | .restorePiece => splitB .temp .piece .decoded some id id .restorePiece .emit
  | .emit => emitFrame .decoded .rev some id .emit .test
  | .flush => moveB .rev .output some id .flush .done
  | .done => .halt

def st (a n fuel dec rev out : List Bool) : K → List Bool
  | .piece => a
  | .count => n
  | .fuel => fuel
  | .decoded => dec
  | .rev => rev
  | .output => out
  | .temp => []

/- One frame per copy, in the same direction as the ordinary list encoding. -/
def bits (a : List Bool) (n : ℕ) : List Bool := (List.replicate n (delimit a)).flatten

lemma bits_succ (a : List Bool) (n : ℕ) : bits a (n+1) = delimit a ++ bits a n := by
  rw [bits,List.replicate_succ,List.flatten_cons]
  rfl

def initial (a : List Bool) (n : ℕ) (out : List Bool) : K → List Bool :=
  st a (List.replicate n true) [] [] [] out

def result (a : List Bool) (n : ℕ) (out : List Bool) : K → List Bool :=
  st a (List.replicate n true) [] [] [] (bits a n ++ out)

private lemma emit_one (a n fuel rev out : List Bool) (v : Bool) :
    RunLe prog (3*a.length+3) ⟨some .copyPiece,v,st a n fuel [] rev out⟩
      ⟨some .test,false,st a n fuel [] ((delimit a).reverse++rev) out⟩ := by
  let S := st a n fuel [] rev out
  let U := st a n fuel a rev out
  have h := ClosestValidityTools.copy_run (M := prog) (a := K.piece) (b := K.decoded) (t := K.temp)
    (first := .copyPiece) (second := .restorePiece) (next := .emit)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have hU : update S K.decoded (S K.piece ++ S K.decoded) = U := by
    funext k
    cases k <;> simp [S,U,st]
  rw [hU,show S K.piece = a from rfl] at h
  obtain ⟨T,hr,hDec,hRev,hFrame⟩ := emitFrame_run (M := prog) (a := K.decoded) (b := K.rev)
    (self := .emit) (next := .test) rfl (by decide) id (fun _ => rfl) a [] false U
    (by simp [EndsBitBlock]) (by simp [U,st])
  have he : T = st a n fuel [] ((delimit a).reverse++rev) out := by
    funext k
    cases k with
    | decoded => exact hDec
    | rev => simpa only [List.map_id,U,st] using hRev
    | _ => exact hFrame _ (by decide) (by decide)
  rw [he] at hr
  exact (h.trans (hr.le le_rfl)).mono (by omega)

private lemma loop_run (a count : List Bool) : ∀ (f : ℕ) (rev out : List Bool) (v : Bool),
    ∃ w, RunLe prog (f*(5*a.length+5)+rev.length+2)
      ⟨some .test,v,st a count (List.replicate f true) [] rev out⟩
      ⟨some .done,w,st a count [] [] [] (rev.reverse++bits a f++out)⟩ := by
  intro f
  induction f with
  | zero =>
    intro rev out v
    let S := st a count [] [] rev out
    have h0 : Run prog 1 ⟨some .test,v,S⟩ ⟨some .flush,false,S⟩ := Run.single rfl
    obtain ⟨w,hr⟩ := ClosestValidityTools.move_run (M := prog) (a := K.rev) (b := K.output)
      (self := .flush) (next := .done) rfl (by decide) S false
    have he : update (update S K.rev []) K.output ((S K.rev).reverse++S K.output) =
        st a count [] [] [] (rev.reverse++bits a 0++out) := by
      funext k
      cases k with
      | output => change rev.reverse++out = (rev.reverse++[])++out; rw [List.append_nil]
      | _ => rfl
    rw [he,show S K.rev = rev from rfl] at hr
    exact ⟨w,((h0.le le_rfl).trans hr).mono (by omega)⟩
  | succ f ih =>
    intro rev out v
    let fuel := List.replicate f true
    have h0 : Run prog 1 ⟨some .test,v,st a count (List.replicate (f+1) true) [] rev out⟩
        ⟨some .copyPiece,true,st a count fuel [] rev out⟩ := by
      apply Run.single
      change (⟨some .copyPiece,true,update (st a count (true::fuel) [] rev out) .fuel fuel⟩ :
        TM2.Cfg (fun _ : K => Bool) Lab Bool) = ⟨some .copyPiece,true,st a count fuel [] rev out⟩
      congr 1
      funext k
      cases k <;> rfl
    have h1 := emit_one a count fuel rev out true
    let rev' := (delimit a).reverse++rev
    obtain ⟨w,hr⟩ := ih rev' out false
    have hOut : rev'.reverse++bits a f++out = rev.reverse++bits a (f+1)++out := by
      simp only [rev',List.reverse_append,List.reverse_reverse,bits_succ,List.append_assoc]
    rw [hOut] at hr
    have hRev : rev'.length = 2*a.length+1+rev.length := by
      simp only [rev',List.length_append,List.length_reverse,length_delimit]
    rw [hRev] at hr
    exact ⟨w,(((h0.le le_rfl).trans h1).trans hr).mono (by
      simp only [Nat.add_mul,Nat.one_mul]; omega)⟩

/- Time grows linearly with the new output length, not with the old output suffix. -/
def time (L n : ℕ) : ℕ := n*(5*L+7)+4

/- Preserve the starting payload and unary count, and prepend exactly the specified frames. -/
theorem run (a : List Bool) (n : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time a.length n) ⟨some .copyFuel,v,initial a n out⟩
      ⟨some .done,w,result a n out⟩ := by
  let S := initial a n out
  have h0 := ClosestValidityTools.copy_run (M := prog) (a := K.count) (b := K.fuel) (t := K.temp)
    (first := .copyFuel) (second := .restoreFuel) (next := .test)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have hS : update S K.fuel (S K.count ++ S K.fuel) =
      st a (List.replicate n true) (List.replicate n true) [] [] out := by
    funext k
    cases k <;> simp [S,initial,st]
  rw [hS,show S K.count = List.replicate n true from rfl,List.length_replicate] at h0
  obtain ⟨w,h1⟩ := loop_run a (List.replicate n true) n [] out false
  simp only [List.length_nil,List.reverse_nil,List.nil_append,Nat.add_zero] at h1
  exact ⟨w,(h0.trans h1).mono (by unfold time; simp only [Nat.mul_add]; omega)⟩

/- The fragment can be called with a remapped stop label. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (a : List Bool) (n : ℕ) (out : List Bool) (v : Bool) (S : ∀ j,
      List (Γ j))
    (hS : Agree E (initial a n out) S) :
    ∃ w T, RunLe M (time a.length n) ⟨some (φ .copyFuel),v,S⟩ ⟨some (φ .done),w,T⟩ ∧
      Agree E (result a n out) T ∧ Frame E S T := by
  obtain ⟨w,hr⟩ := run a n out v
  obtain ⟨T,ht,ha,hf⟩ := runLe_embed φ he hr hS
  exact ⟨w,T,ht,ha,hf⟩

end Cslib.Complexity.PolynomialEncoding.RepeatDelimited
