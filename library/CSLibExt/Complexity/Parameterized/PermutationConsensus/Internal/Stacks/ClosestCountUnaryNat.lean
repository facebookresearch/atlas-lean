/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # A binary copy of a known unary alphabet size -/

namespace Cslib.Complexity.PolynomialEncoding.CountUnaryNat

open Function _root_.Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding

inductive K | input | fuel | value | temp
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.input,.fuel,.value,.temp] (by intro k; cases k <;> decide)

inductive Lab | copy | restore | next | inc | back | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList [.copy,.restore,.next,.inc,.back,.done]
  (by intro l; cases l <;> decide)

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .input .temp some id .copy .restore
  | .restore => splitB .temp .input .fuel some id id .restore .next
  | .next => .peek .fuel (fun _ b => b.isSome) <| .branch id
      (.pop .fuel (fun v _ => v) (.goto fun _ => .inc)) (.goto fun _ => .done)
  | .inc => ClosestBinarySucc.carry .value .temp .inc .back
  | .back => moveB .temp .value some id .back .next
  | .done => .halt

def st (n q count : ℕ) : K → List Bool
  | .input => List.replicate n true
  | .fuel => List.replicate q true
  | .value => encodeNat count
  | .temp => []

private lemma loop_run (n B : ℕ) : ∀ (f i : ℕ) (v : Bool), i+f ≤ B →
    RunLe prog (f*(2*B+3)+1) ⟨some .next,v,st n f i⟩
      ⟨some .done,false,st n 0 (i+f)⟩ := by
  intro f
  induction f with
  | zero =>
    intro i v _
    have h : Run prog 1 ⟨some .next,v,st n 0 i⟩ ⟨some .done,false,st n 0 i⟩ := Run.single rfl
    simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using h.le le_rfl
  | succ f ih =>
    intro i v hB
    have h : Run prog 1 ⟨some .next,v,st n (f+1) i⟩ ⟨some .inc,true,st n f i⟩ := by
      apply Run.single
      change (⟨some .inc,true,update (st n (f+1) i) .fuel (List.replicate f true)⟩ :
        TM2.Cfg (fun _ : K => Bool) Lab Bool) = ⟨some .inc,true,st n f i⟩
      congr 1
      funext k
      cases k <;> rfl
    obtain ⟨w,h1⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := K.value) (t := K.temp)
      (self := .inc) (back := .back) (next := .next) rfl rfl (by decide) (st n f i) true rfl i rfl
    have he : update (st n f i) .value (encodeNat (i+1)) = st n f (i+1) := by
      funext k
      cases k <;> rfl
    rw [he] at h1
    have ht := ih (i+1) w (by omega)
    rw [show i+1+f=i+(f+1) by omega] at ht
    have hs : i.size ≤ B := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    exact (((h.le le_rfl).trans h1).trans ht).mono (by
      simp only [Nat.add_mul,Nat.one_mul]
      omega)

def time (n : ℕ) : ℕ := 2*n+2 + n*(2*n+3)+1

/- The supplied unary clock is preserved. The binary payload appears on `.value`. -/
theorem run (n : ℕ) (v : Bool) :
    RunLe prog (time n) ⟨some .copy,v,st n 0 0⟩ ⟨some .done,false,st n 0 n⟩ := by
  let S := st n 0 0
  have h := ClosestValidityTools.copy_run (M := prog) (a := K.input) (b := K.fuel) (t := K.temp)
    (first := .copy) (second := .restore) (next := .next) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have hS : update S .fuel (S .input ++ S .fuel) = st n n 0 := by
    funext k
    cases k <;> simp [S,st]
  rw [hS,show S .input = List.replicate n true from rfl,List.length_replicate] at h
  have ht := loop_run n n n 0 false (Nat.zero_add n).le
  rw [Nat.zero_add] at ht
  exact (h.trans ht).mono (by unfold time; omega)

/- Same conversion inside a caller, with named entry and return labels. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (n : ℕ) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (st n 0 0) S) :
    ∃ T, RunLe M (time n) ⟨some (φ .copy),v,S⟩ ⟨some (φ .done),false,T⟩ ∧
      Agree E (st n 0 n) T ∧ Frame E S T :=
  runLe_embed φ he (run n v) hS

end Cslib.Complexity.PolynomialEncoding.CountUnaryNat
