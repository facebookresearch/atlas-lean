/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedian.Col3Correct
public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
public import CSLibExt.Computability.Complexity.PairEncodingConverter
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.Host
import Mathlib.Data.List.TakeWhile

/-!
# Polynomial-time TM2 emitter for the 3-COLOR to DCJ median reduction

Compiles a finite unary-register program over `TM2` (reusing
`Cslib.Complexity.PolynomialEncoding.UnaryNat`, `emitFrame`, `moveB`, `splitB`, `cmpB`, and
`Host.isPolyTime_reduction`) to emit the canonical bitstring encoding
`MetaMathlibExt.BitstringEncoding.bitEncode (colInstance n es)` from any unary 3-COLOR graph
encoding `Cslib.Complexity.Karp.encodeE n es` in polynomial time.

The register-machine compiler, the emission schedule for `colInstance n es`, and the polynomial
step bound are derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Emit

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding

-- ### Unary register machine compiled onto `TM2`

inductive Reg
  | rN | rE | rQ | rQ6 | rQ18 | rCB | rV | rK
  | rX | rY | rC1 | rC2 | rC3 | rU | rW | rB1 | rB2 | rJ
  deriving DecidableEq

instance : Fintype Reg where
  elems := ⟨↑[Reg.rN, .rE, .rQ, .rQ6, .rQ18, .rCB, .rV, .rK,
    .rX, .rY, .rC1, .rC2, .rC3, .rU, .rW, .rB1, .rB2, .rJ], by decide⟩
  complete := fun x => by cases x <;> decide

inductive Aux
  | inp | acc | pay | out | tmp | tmp2 | gb
  deriving DecidableEq

instance : Fintype Aux where
  elems := ⟨↑[Aux.inp, .acc, .pay, .out, .tmp, .tmp2, .gb], by decide⟩
  complete := fun x => by cases x <;> decide

inductive Own
  | reg (r : Reg)
  | aux (a : Aux)
  deriving DecidableEq

noncomputable instance : Fintype Own := Fintype.ofEquiv (Reg ⊕ Aux)
  { toFun := fun | .inl r => .reg r | .inr a => .aux a
    invFun := fun | .reg r => .inl r | .aux a => .inr a
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by cases x <;> rfl }

inductive K
  | ss (k : EmitSS.K)
  | own (o : Own)
  deriving DecidableEq

noncomputable instance : Fintype K := Fintype.ofEquiv (EmitSS.K ⊕ Own)
  { toFun := fun | .inl k => .ss k | .inr o => .own o
    invFun := fun | .ss k => .inl k | .own o => .inr o
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by cases x <;> rfl }

@[reducible] def Γ : K → Type
  | .ss k => EmitSS.Γ k
  | .own _ => Bool

instance instFintypeΓ : ∀ k : K, Fintype (Γ k)
  | .ss k => by cases k <;> infer_instance
  | .own _ => inferInstanceAs (Fintype Bool)

def embSS : SEmb EmitSS.Γ Γ where
  e := K.ss
  inj _ _ h := K.ss.inj h
  ι _ := Equiv.refl _

abbrev kReg (r : Reg) : K := .own (.reg r)
abbrev kAux (a : Aux) : K := .own (.aux a)

inductive SubLab
  | entry | s1 | s2 | s3 | s4
  | unY (l : UnaryNat.Lab)
  | unX (l : UnaryNat.Lab)
  | unK (l : UnaryNat.Lab)
  deriving DecidableEq

noncomputable instance : Fintype SubLab :=
  Fintype.ofEquiv (Fin 5 ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab)
  { toFun := fun
      | .inl ⟨0, _⟩ => .entry
      | .inl ⟨1, _⟩ => .s1
      | .inl ⟨2, _⟩ => .s2
      | .inl ⟨3, _⟩ => .s3
      | .inl ⟨4, _⟩ => .s4
      | .inr (.inl l) => .unY l
      | .inr (.inr (.inl l)) => .unX l
      | .inr (.inr (.inr l)) => .unK l
    invFun := fun
      | .entry => .inl ⟨0, by decide⟩
      | .s1 => .inl ⟨1, by decide⟩
      | .s2 => .inl ⟨2, by decide⟩
      | .s3 => .inl ⟨3, by decide⟩
      | .s4 => .inl ⟨4, by decide⟩
      | .unY l => .inr (.inl l)
      | .unX l => .inr (.inr (.inl l))
      | .unK l => .inr (.inr (.inr l))
    left_inv := fun x => by
      rcases x with ⟨n, hn⟩ | l | l | l
      · match n, hn with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
        | 4, _ => rfl
      · rfl
      · rfl
      · rfl
    right_inv := fun x => by cases x <;> rfl }

inductive Instr (PC : Type)
  | halt
  | clear (r : Reg) (next : PC)
  | addConst (r : Reg) (k : ℕ) (next : PC)
  | subConst (r : Reg) (k : ℕ) (next : PC)
  | addMul (dst src : Reg) (k : ℕ) (hd : dst ≠ src) (next : PC)
  | dec (r : Reg) (nz z : PC)
  | isZero (r : Reg) (z nz : PC)
  | cmpEq (r1 r2 : Reg) (hd : r1 ≠ r2) (eq ne : PC)
  | rdUnary (r : Reg) (ok bad : PC)
  | inpEmpty (emp nonemp : PC)
  | copyInpCount (regE : Reg) (ok bad : PC)
  | emitPair (scale offX offY : ℕ) (next : PC)
  | flushList (next : PC)
  | emitGenes (r : Reg) (next : PC)
  | emitK (r : Reg) (next : PC)
  | finishOut (next : PC)

def popN {Λ : Type} (k : K) : ℕ → TM2.Stmt Γ Λ Bool → TM2.Stmt Γ Λ Bool
  | 0, s => s
  | n + 1, s => .pop k (fun _ _ => false) (popN k n s)

def moveMul {Λ : Type} (src dst : K) (a : Γ dst) (m : ℕ) (self next : Λ) : TM2.Stmt Γ Λ Bool :=
  .peek src (fun _ o => o.isSome) <| .branch id
    (.pop src (fun _ _ => true) <| pushList dst (List.replicate m a) (.goto fun _ => self))
    (.goto fun _ => next)

def splitMul {Λ : Type} (src dst1 dst2 : K) (a1 : Γ dst1) (a2 : Γ dst2) (m : ℕ)
    (self next : Λ) : TM2.Stmt Γ Λ Bool :=
  .peek src (fun _ o => o.isSome) <| .branch id
    (.pop src (fun _ _ => true) <| .push dst1 (fun _ => a1) <|
      pushList dst2 (List.replicate m a2) (.goto fun _ => self))
    (.goto fun _ => next)

def compileInstr {PC : Type} (p : PC) : Instr PC → SubLab → TM2.Stmt Γ (PC × SubLab) Bool
  | .halt, _ => .halt
  | .clear r next, .entry => moveB (kReg r) (kAux .gb) some id (p, .entry) (next, .entry)
  | .clear _ _, _ => .halt
  | .addConst r k next, .entry =>
    pushList (kReg r) (List.replicate k true) (.goto fun _ => (next, .entry))
  | .addConst _ _ _, _ => .halt
  | .subConst r k next, .entry => popN (kReg r) k (.goto fun _ => (next, .entry))
  | .subConst _ _ _, _ => .halt
  | .addMul _ src _ _ _, .entry =>
      moveB (kReg src) (kAux .tmp) some id (p, .entry) (p, .s1)
  | .addMul dst src k _ next, .s1 =>
      splitMul (kAux .tmp) (kReg src) (kReg dst) true true k (p, .s1) (next, .entry)
  | .addMul _ _ _ _ _, _ => .halt
  | .dec r nz z, .entry =>
      .pop (kReg r) (fun _ o => o.isSome) <|
        .branch id (.goto fun _ => (nz, .entry)) (.goto fun _ => (z, .entry))
  | .dec _ _ _, _ => .halt
  | .isZero r z nz, .entry =>
      .peek (kReg r) (fun _ o => o.isSome) <|
        .branch id (.goto fun _ => (nz, .entry)) (.goto fun _ => (z, .entry))
  | .isZero _ _ _, _ => .halt
  | .cmpEq r1 r2 _ _ _, .entry =>
      cmpB (kReg r1) (kReg r2) (kAux .tmp) (kAux .tmp2) some some id id
        (p, .entry) (p, .s1) (p, .s3)
  | .cmpEq r1 _ _ _ _, .s1 => moveB (kAux .tmp) (kReg r1) some id (p, .s1) (p, .s2)
  | .cmpEq _ r2 _ eq _, .s2 => moveB (kAux .tmp2) (kReg r2) some id (p, .s2) (eq, .entry)
  | .cmpEq r1 _ _ _ _, .s3 => moveB (kAux .tmp) (kReg r1) some id (p, .s3) (p, .s4)
  | .cmpEq _ r2 _ _ ne, .s4 => moveB (kAux .tmp2) (kReg r2) some id (p, .s4) (ne, .entry)
  | .cmpEq _ _ _ _ _, _ => .halt
  | .rdUnary r _ _, .entry =>
    moveB (kAux .inp) (kReg r) GraphColoring.Transducer.dOne (fun _ => true) (p, .entry) (p, .s1)
  | .rdUnary _ ok bad, .s1 =>
      .pop (kAux .inp) (fun _ o => o.isSome) <|
        .branch id (.goto fun _ => (ok, .entry)) (.goto fun _ => (bad, .entry))
  | .rdUnary _ _ _, _ => .halt
  | .inpEmpty emp nonemp, .entry =>
      .peek (kAux .inp) (fun _ o => o.isSome) <|
        .branch id (.goto fun _ => (nonemp, .entry)) (.goto fun _ => (emp, .entry))
  | .inpEmpty _ _, _ => .halt
  | .copyInpCount _ _ _, .entry =>
      .peek (kAux .inp) (fun _ o => o.isSome) <| .branch id
        (.pop (kAux .inp) (fun _ o => o.getD false) <|
          .push (kAux .tmp) id <|
          .branch id (.goto fun _ => (p, .entry)) (.goto fun _ => (p, .s1)))
        (.goto fun _ => (p, .s2))
  | .copyInpCount regE _ bad, .s1 =>
      .peek (kAux .inp) (fun _ o => o.isSome) <| .branch id
        (.pop (kAux .inp) (fun _ o => o.getD false) <|
          .push (kAux .tmp) id <|
          .branch id (.goto fun _ => (p, .s1))
            (.push (kReg regE) (fun _ => true) <| .goto fun _ => (p, .entry)))
        (.goto fun _ => (bad, .entry))
  | .copyInpCount _ ok _, .s2 => moveB (kAux .tmp) (kAux .inp) some id (p, .s2) (ok, .entry)
  | .copyInpCount _ _ _, _ => .halt
  | .emitPair scale _ _ _, .entry =>
      moveMul (kReg .rY) (.ss .A) EmitSS.U scale (p, .entry) (p, .s1)
  | .emitPair _ _ offY _, .s1 =>
      pushList (.ss .A) (List.replicate offY EmitSS.U) (.goto fun _ => (p, .unY (.emit .hv)))
  | .emitPair _ _ _ _, .unY l =>
      mapS embSS (fun l' => if l' = .done then (p, .s2) else (p, .unY l')) (UnaryNat.prog false l)
  | .emitPair scale _ _ _, .s2 =>
      moveMul (kReg .rX) (.ss .A) EmitSS.U scale (p, .s2) (p, .s3)
  | .emitPair _ offX _ _, .s3 =>
      pushList (.ss .A) (List.replicate offX EmitSS.U) (.goto fun _ => (p, .unX (.emit .hv)))
  | .emitPair _ _ _ _, .unX l =>
      mapS embSS (fun l' => if l' = .done then (p, .s4) else (p, .unX l')) (UnaryNat.prog true l)
  | .emitPair _ _ _ next, .s4 =>
      emitFrame (.ss .O) (kAux .acc) some id (p, .s4) (next, .entry)
  | .emitPair _ _ _ _, _ => .halt
  | .flushList _, .entry => moveB (kAux .acc) (kAux .pay) some id (p, .entry) (p, .s1)
  | .flushList _, .s1 => emitFrame (kAux .pay) (kAux .acc) some id (p, .s1) (p, .s2)
  | .flushList next, .s2 => moveB (kAux .acc) (kAux .out) some id (p, .s2) (next, .entry)
  | .flushList _, _ => .halt
  | .emitGenes r _, .entry =>
      .pop (kReg r) (fun _ o => o.isSome) <| .branch id
        (.push (kAux .pay) (fun _ => false) <| .push (kAux .pay) (fun _ => true) <|
          .push (kAux .pay) (fun _ => true) <| .goto fun _ => (p, .entry))
        (.goto fun _ => (p, .s1))
  | .emitGenes _ _, .s1 => emitFrame (kAux .pay) (kAux .acc) some id (p, .s1) (p, .s2)
  | .emitGenes _ next, .s2 => moveB (kAux .acc) (kAux .out) some id (p, .s2) (next, .entry)
  | .emitGenes _ _, _ => .halt
  | .emitK r _, .entry => moveMul (kReg r) (.ss .A) EmitSS.U 1 (p, .entry) (p, .unK (.emit .hv))
  | .emitK _ _, .unK l =>
      mapS embSS (fun l' => if l' = .done then (p, .s1) else (p, .unK l')) (UnaryNat.prog false l)
  | .emitK _ _, .s1 => moveB (.ss .O) (kAux .tmp) some id (p, .s1) (p, .s2)
  | .emitK _ next, .s2 => moveB (kAux .tmp) (kAux .out) some id (p, .s2) (next, .entry)
  | .emitK _ _, _ => .halt
  | .finishOut _, .entry => moveB (kAux .out) (kAux .tmp) some id (p, .entry) (p, .s1)
  | .finishOut next, .s1 => moveB (kAux .tmp) (.ss .O) some id (p, .s1) (next, .entry)
  | .finishOut _, _ => .halt

def compileProg {PC : Type} (code : PC → Instr PC) : PC × SubLab → TM2.Stmt Γ (PC × SubLab) Bool :=
  fun ⟨p, s⟩ => compileInstr p (code p) s

structure MState where
  regs : Reg → ℕ
  inp  : List Bool
  acc  : List Bool
  out  : List Bool
  gb   : List Bool

def MState.setReg (st : MState) (r : Reg) (v : ℕ) : MState :=
  { st with regs := Function.update st.regs r v }

def cfg (st : MState) (o : List Bool := []) : ∀ k : K, List (Γ k)
  | .ss .O => o
  | .ss _ => []
  | .own (.reg r) => List.replicate (st.regs r) true
  | .own (.aux .inp) => st.inp
  | .own (.aux .acc) => st.acc
  | .own (.aux .out) => st.out
  | .own (.aux .gb) => st.gb
  | .own (.aux .pay) => []
  | .own (.aux .tmp) => []
  | .own (.aux .tmp2) => []

private theorem stepAux_popN {Λ : Type} (k : K) (m : ℕ) (s : TM2.Stmt Γ Λ Bool)
    (v : Bool) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (popN k m s) v S =
      TM2.stepAux s (if m = 0 then v else false) (update S k ((S k).drop m)) := by
  induction m generalizing v S with
  | zero => simp [popN]
  | succ m ih =>
    simp only [popN, TM2.stepAux, Nat.succ_ne_zero, ↓reduceIte]
    rw [ih, update_idem, update_self]
    have hdrop : ((S k).tail).drop m = (S k).drop (m + 1) := by
      cases S k <;> simp
    rw [hdrop]
    by_cases hm : m = 0 <;> simp [hm]

private theorem moveMul_run {Λ : Type} {M : Λ → TM2.Stmt Γ Λ Bool} {src dst : K}
    {a : Γ dst} {m : ℕ} {self next : Λ} (hM : M self = moveMul src dst a m self next)
    (hne : src ≠ dst) (n : ℕ) :
    ∀ (v : Bool) (S : ∀ j, List (Γ j)) (xs : List (Γ src)),
      S src = xs → xs.length = n →
      ∃ w S', Run M (n + 1) ⟨some self, v, S⟩ ⟨some next, w, S'⟩ ∧
        S' src = [] ∧ S' dst = List.replicate (m * n) a ++ S dst ∧
        ∀ k, k ≠ src → k ≠ dst → S' k = S k := by
  induction n with
  | zero =>
    intro v S xs hS hlen
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨false, S, Run.single ?_, hS, by simp, fun _ _ _ => rfl⟩
    simp [hM, moveMul, TM2.stepAux, hS]
  | succ n ih =>
    intro v S xs hS hlen
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let T := update (update S src xs) dst (List.replicate m a ++ S dst)
      have hstep : Run M 1 ⟨some self, v, S⟩ ⟨some self, true, T⟩ := by
        apply Run.single
        simp [hM, moveMul, TM2.stepAux, hS, stepAux_pushList, List.reverse_replicate,
          update_of_ne hne.symm, T]
      obtain ⟨w, U, hr, hsrc, hdst, hoth⟩ := ih true T xs
        (by simp [T, hne]) hlen
      refine ⟨w, U, (hstep.trans hr).of_eq (by omega), hsrc, ?_, ?_⟩
      · rw [hdst]
        simp only [T, update_self, ← List.append_assoc, ← List.replicate_add,
          show m * n + m = m * (n + 1) by ring]
      · intro k h1 h2
        rw [hoth k h1 h2]
        simp [T, h1, h2]

private theorem splitMul_run {Λ : Type} {M : Λ → TM2.Stmt Γ Λ Bool} {src dst1 dst2 : K}
    {a1 : Γ dst1} {a2 : Γ dst2} {m : ℕ} {self next : Λ}
    (hM : M self = splitMul src dst1 dst2 a1 a2 m self next)
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2) (n : ℕ) :
    ∀ (v : Bool) (S : ∀ j, List (Γ j)) (xs : List (Γ src)),
      S src = xs → xs.length = n →
      ∃ w S', Run M (n + 1) ⟨some self, v, S⟩ ⟨some next, w, S'⟩ ∧
        S' src = [] ∧ S' dst1 = List.replicate n a1 ++ S dst1 ∧
        S' dst2 = List.replicate (m * n) a2 ++ S dst2 ∧
        ∀ k, k ≠ src → k ≠ dst1 → k ≠ dst2 → S' k = S k := by
  induction n with
  | zero =>
    intro v S xs hS hlen
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨false, S, Run.single ?_, hS, by simp, by simp, fun _ _ _ _ => rfl⟩
    simp [hM, splitMul, TM2.stepAux, hS]
  | succ n ih =>
    intro v S xs hS hlen
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let T := update (update (update S src xs) dst1 (a1 :: S dst1))
        dst2 (List.replicate m a2 ++ S dst2)
      have hstep : Run M 1 ⟨some self, v, S⟩ ⟨some self, true, T⟩ := by
        apply Run.single
        simp [hM, splitMul, TM2.stepAux, hS, stepAux_pushList, List.reverse_replicate,
          update_of_ne h1.symm,
          update_of_ne h2.symm, update_of_ne h12.symm, T]
      obtain ⟨w, U, hr, hsrc, hd1, hd2, hoth⟩ := ih true T xs
        (by simp [T, h1, h2]) hlen
      refine ⟨w, U, (hstep.trans hr).of_eq (by omega), hsrc, ?_, ?_, ?_⟩
      · rw [hd1]
        simp only [T, update_of_ne h12, update_self, List.replicate_succ', List.append_assoc,
          List.singleton_append]
      · rw [hd2]
        simp only [T, update_self, ← List.append_assoc, ← List.replicate_add,
          show m * n + m = m * (n + 1) by ring]
      · intro k hk0 hk1 hk2
        rw [hoth k hk0 hk1 hk2]
        simp [T, hk0, hk1, hk2]

private theorem cfg_ext {S : ∀ k, List (Γ k)} {st : MState} {o : List Bool}
    (hss : ∀ k, k ≠ EmitSS.K.O → S (.ss k) = []) (hO : S (.ss .O) = o)
    (hr : ∀ r, S (kReg r) = List.replicate (st.regs r) true)
    (hi : S (kAux .inp) = st.inp) (ha : S (kAux .acc) = st.acc)
    (hp : S (kAux .pay) = []) (ho : S (kAux .out) = st.out)
    (ht : S (kAux .tmp) = []) (ht2 : S (kAux .tmp2) = [])
    (hg : S (kAux .gb) = st.gb) : S = cfg st o := by
  funext k
  rcases k with k | (r | a)
  · by_cases hk : k = .O
    · subst hk; exact hO
    · rw [hss k hk]; cases k <;> first | rfl | exact absurd rfl hk
  · exact hr r
  · cases a <;> assumption

private theorem cfg_ss_ne (st : MState) (o : List Bool) (k : EmitSS.K) (hk : k ≠ .O) :
    cfg st o (.ss k) = [] := by
  cases k <;> first | rfl | exact absurd rfl hk

private theorem exec_clear {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .clear r next) (st : MState) (w : Bool) :
    ∃ w' g', RunLe (compileProg code) (st.regs r + 1)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w', cfg { st.setReg r 0 with gb := g' }⟩ := by
  obtain ⟨w', S', hr, h1, h2, hoth⟩ := moveB_run (M := compileProg code)
    (self := (p, .entry)) (next := (next, .entry)) (a := kReg r) (b := kAux .gb)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    (List.replicate (st.regs r) true) (List.replicate (st.regs r) true) [] w (cfg st)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have heq : S' = cfg { st.setReg r 0 with gb := S' (kAux .gb) } := by
    refine cfg_ext
      (fun k hk => (hoth (K.ss k) (by simp) (by simp)).trans (cfg_ss_ne st [] k hk))
      ((hoth (.ss .O) (by simp) (by simp)).trans rfl) (fun r' => ?_)
      ((hoth (kAux .inp) (by simp) (by simp)).trans rfl)
      ((hoth (kAux .acc) (by simp) (by simp)).trans rfl)
      ((hoth (kAux .pay) (by simp) (by simp)).trans rfl)
      ((hoth (kAux .out) (by simp) (by simp)).trans rfl)
      ((hoth (kAux .tmp) (by simp) (by simp)).trans rfl)
      ((hoth (kAux .tmp2) (by simp) (by simp)).trans rfl) rfl
    by_cases hrr : r' = r
    · subst hrr; simp [MState.setReg, h1]
    · simp [MState.setReg, hrr, hoth (kReg r') (by simp [hrr]) (by simp), cfg]
  rw [heq] at hr
  exact ⟨w', S' (kAux .gb), hr.le (by simp)⟩

private theorem exec_addConst {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg} {k : ℕ}
    (hc : code p = .addConst r k next) (st : MState) (w : Bool) :
    RunLe (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w, cfg (st.setReg r (st.regs r + k))⟩ := by
  have hstep : Run (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w,
        update (cfg st) (kReg r) (List.replicate k true ++ List.replicate (st.regs r) true)⟩ := by
    apply Run.single
    simp [compileProg, hc, compileInstr, stepAux_pushList, List.reverse_replicate,
      TM2.stepAux, cfg]
  have heq : update (cfg st) (kReg r)
      (List.replicate k true ++ List.replicate (st.regs r) true) =
      cfg (st.setReg r (st.regs r + k)) := by
    refine cfg_ext (fun j hj => by simp [cfg_ss_ne st [] j hj]) (by simp [cfg])
      (fun r' => ?_) (by simp [MState.setReg, cfg]) (by simp [MState.setReg, cfg])
      (by simp [cfg]) (by simp [MState.setReg, cfg])
      (by simp [cfg]) (by simp [cfg]) (by simp [MState.setReg, cfg])
    by_cases hrr : r' = r
    · subst hrr
      simp only [update_self, MState.setReg, ← List.replicate_add, Nat.add_comm]
    · simp [MState.setReg, hrr, cfg]
  rw [heq] at hstep
  exact hstep.le le_rfl

private theorem exec_subConst {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg} {k : ℕ}
    (hc : code p = .subConst r k next) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w', cfg (st.setReg r (st.regs r - k))⟩ := by
  refine ⟨if k = 0 then w else false, ?_⟩
  have hstep : Run (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), if k = 0 then w else false,
        update (cfg st) (kReg r) ((List.replicate (st.regs r) true).drop k)⟩ := by
    apply Run.single
    simp [compileProg, hc, compileInstr, stepAux_popN, TM2.stepAux, cfg]
  have heq : update (cfg st) (kReg r) ((List.replicate (st.regs r) true).drop k) =
      cfg (st.setReg r (st.regs r - k)) := by
    refine cfg_ext (fun j hj => by simp [cfg_ss_ne st [] j hj]) (by simp [cfg])
      (fun r' => ?_) (by simp [MState.setReg, cfg]) (by simp [MState.setReg, cfg])
      (by simp [cfg]) (by simp [MState.setReg, cfg])
      (by simp [cfg]) (by simp [cfg]) (by simp [MState.setReg, cfg])
    by_cases hrr : r' = r
    · subst hrr; simp [MState.setReg]
    · simp [MState.setReg, hrr, cfg]
  rw [heq] at hstep
  exact hstep.le le_rfl

private theorem exec_addMul {PC : Type} {code : PC → Instr PC} {p next : PC}
    {dst src : Reg} {k : ℕ} {hd : dst ≠ src}
    (hc : code p = .addMul dst src k hd next) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) (2 * st.regs src + 2)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w', cfg (st.setReg dst (st.regs dst + k * st.regs src))⟩ := by
  obtain ⟨w₁, S₁, hr₁, h1a, h1b, h1o⟩ := moveB_run (M := compileProg code)
    (self := (p, .entry)) (next := (p, .s1)) (a := kReg src) (b := kAux .tmp)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    (List.replicate (st.regs src) true) (List.replicate (st.regs src) true) [] w (cfg st)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have htmp : S₁ (kAux .tmp) = List.replicate (st.regs src) true := by
    simpa [cfg] using h1b
  obtain ⟨w₂, S₂, hr₂, h2t, h2s, h2d, h2o⟩ := splitMul_run (M := compileProg code)
    (self := (p, .s1)) (next := (next, .entry)) (src := kAux .tmp)
    (dst1 := kReg src) (dst2 := kReg dst) (a1 := true) (a2 := true) (m := k)
    (by simp [compileProg, hc, compileInstr]) (by simp) (by simp)
    (by simp [hd.symm]) (st.regs src) w₁ S₁ (List.replicate (st.regs src) true) htmp (by simp)
  have heq : S₂ = cfg (st.setReg dst (st.regs dst + k * st.regs src)) := by
    refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ ?_ ?_ ?_ h2t ?_ ?_
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans (cfg_ss_ne st [] j hj))
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl)
    · by_cases hds : r' = dst
      · subst hds
        rw [h2d, h1o (kReg r') (by simp [hd]) (by simp)]
        simp only [cfg, MState.setReg, update_self, ← List.replicate_add, Nat.add_comm]
      · by_cases hsr : r' = src
        · subst hsr
          rw [h2s, h1a]
          simp [MState.setReg, hds]
        · rw [h2o (kReg r') (by simp) (by simp [hsr]) (by simp [hds]),
            h1o (kReg r') (by simp [hsr]) (by simp)]
          simp [MState.setReg, hds, cfg]
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl)
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl)
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl)
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl)
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl)
    · exact (h2o _ (by simp) (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl)
  rw [heq] at hr₂
  refine ⟨w₂, (hr₁.trans hr₂).le (by simp; omega)⟩

private theorem exec_dec_pos {PC : Type} {code : PC → Instr PC} {p nz z : PC} {r : Reg}
    (hc : code p = .dec r nz z) (st : MState) (m : ℕ) (hm : st.regs r = m + 1) (w : Bool) :
    RunLe (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (nz, .entry), true, cfg (st.setReg r m)⟩ := by
  have hstep : Run (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (nz, .entry), true, update (cfg st) (kReg r) (List.replicate m true)⟩ := by
    apply Run.single
    simp [compileProg, hc, compileInstr, TM2.stepAux, cfg, hm, List.replicate_succ]
  have heq : update (cfg st) (kReg r) (List.replicate m true) = cfg (st.setReg r m) := by
    refine cfg_ext (fun j hj => by simp [cfg_ss_ne st [] j hj]) (by simp [cfg])
      (fun r' => ?_) (by simp [MState.setReg, cfg]) (by simp [MState.setReg, cfg])
      (by simp [cfg]) (by simp [MState.setReg, cfg])
      (by simp [cfg]) (by simp [cfg]) (by simp [MState.setReg, cfg])
    by_cases hrr : r' = r
    · subst hrr; simp [MState.setReg]
    · simp [MState.setReg, hrr, cfg]
  rw [heq] at hstep
  exact hstep.le le_rfl

private theorem exec_dec_zero {PC : Type} {code : PC → Instr PC} {p nz z : PC} {r : Reg}
    (hc : code p = .dec r nz z) (st : MState) (hm : st.regs r = 0) (w : Bool) :
    RunLe (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (z, .entry), false, cfg st⟩ := by
  have hstep : Run (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (z, .entry), false, update (cfg st) (kReg r) []⟩ := by
    apply Run.single
    simp [compileProg, hc, compileInstr, TM2.stepAux, cfg, hm]
  have heq : update (cfg st) (kReg r) [] = cfg st := by
    refine cfg_ext (fun j hj => by simp [cfg_ss_ne st [] j hj]) (by simp [cfg])
      (fun r' => ?_) (by simp [cfg]) (by simp [cfg]) (by simp [cfg]) (by simp [cfg])
      (by simp [cfg]) (by simp [cfg]) (by simp [cfg])
    by_cases hrr : r' = r
    · subst hrr; simp [hm]
    · simp [hrr, cfg]
  rw [heq] at hstep
  exact hstep.le le_rfl

private theorem exec_isZero {PC : Type} {code : PC → Instr PC} {p z nz : PC} {r : Reg}
    (hc : code p = .isZero r z nz) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (if st.regs r = 0 then z else nz, .entry), w', cfg st⟩ := by
  cases h : st.regs r with
  | zero =>
    refine ⟨false, (Run.single ?_).le le_rfl⟩
    simp [compileProg, hc, compileInstr, TM2.stepAux, cfg, h]
  | succ m =>
    refine ⟨true, (Run.single ?_).le le_rfl⟩
    simp [compileProg, hc, compileInstr, TM2.stepAux, cfg, h, List.replicate_succ]

private theorem exec_cmpEq {PC : Type} {code : PC → Instr PC} {p eq ne : PC}
    {r1 r2 : Reg} {hd : r1 ≠ r2}
    (hc : code p = .cmpEq r1 r2 hd eq ne) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) (3 * st.regs r1 + 3)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (if st.regs r1 = st.regs r2 then eq else ne, .entry), w', cfg st⟩ := by
  have hd4 : Distinct4 (kReg r1) (kReg r2) (kAux .tmp) (kAux .tmp2) :=
    ⟨by simp [hd], by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨c, w₁, S₁, hcu, hcw, _, hr₁, h1a, h1b, h1ta, h1tb, h1o⟩ :=
    cmpB_run (M := compileProg code) (self := (p, .entry))
      (eqL := (p, .s1)) (neL := (p, .s3)) (a := kReg r1) (b := kReg r2)
      (ta := kAux .tmp) (tb := kAux .tmp2) (da := some) (db := some) (ea := id) (eb := id)
      (by simp [compileProg, hc, compileInstr]) hd4
      (List.replicate (st.regs r1) true) (List.replicate (st.regs r2) true)
      (List.replicate (st.regs r1) true) [] (List.replicate (st.regs r2) true) []
      w (cfg st) (by simp [cfg]) (by simp [cfg]) (by simp [IsBitBlock]) (by simp [IsBitBlock])
      rfl rfl
  have hclen : c.length ≤ st.regs r1 := by
    have := hcu.length_le; simpa using this
  have hceq1 : c ++ (List.replicate (st.regs r1) true).drop c.length =
      List.replicate (st.regs r1) true := by
    obtain ⟨t, ht⟩ := hcu; rw [← ht, List.drop_left]
  have hceq2 : c ++ (List.replicate (st.regs r2) true).drop c.length =
      List.replicate (st.regs r2) true := by
    obtain ⟨t, ht⟩ := hcw; rw [← ht, List.drop_left]
  have heq_iff : (List.replicate (st.regs r1) true = List.replicate (st.regs r2) true) ↔
      st.regs r1 = st.regs r2 := by
    constructor
    · intro h; simpa using congrArg List.length h
    · intro h; rw [h]
  by_cases hcond : st.regs r1 = st.regs r2
  · have hcond' : List.replicate (st.regs r1) true = List.replicate (st.regs r2) true :=
      heq_iff.2 hcond
    simp only [hcond', ↓reduceIte] at hr₁
    obtain ⟨w₂, S₂, hr₂, h2ta, h2a, h2o⟩ := moveB_run (M := compileProg code)
      (self := (p, .s1)) (next := (p, .s2)) (a := kAux .tmp) (b := kReg r1)
      (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
      c.reverse c.reverse [] w₁ S₁ (by simpa [cfg] using h1ta) (by simp [IsBitBlock]) rfl
    obtain ⟨w₃, S₃, hr₃, h3tb, h3b, h3o⟩ := moveB_run (M := compileProg code)
      (self := (p, .s2)) (next := (eq, .entry)) (a := kAux .tmp2) (b := kReg r2)
      (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
      c.reverse c.reverse [] w₂ S₂
      (by rw [h2o _ (by simp) (by simp)]; simpa [cfg] using h1tb)
      (by simp [IsBitBlock]) rfl
    have hS3 : S₃ = cfg st := by
      refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ ?_ ?_ ?_ ?_ h3tb ?_
      · exact (h3o _ (by simp) (by simp)).trans
          ((h2o _ (by simp) (by simp)).trans
            ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans (cfg_ss_ne st [] j hj)))
      · exact (h3o _ (by simp) (by simp)).trans
          ((h2o _ (by simp) (by simp)).trans
            ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · by_cases hr2 : r' = r2
        · subst hr2
          rw [h3b, h2o (kReg r') (by simp) (by simp [hd.symm]), h1b]
          simpa [cfg] using hceq2
        · by_cases hr1 : r' = r1
          · subst hr1
            rw [h3o (kReg r') (by simp) (by simp [hr2]), h2a, h1a]
            simpa [cfg] using hceq1
          · exact (h3o _ (by simp) (by simp [hr2])).trans
              ((h2o _ (by simp) (by simp [hr1])).trans
                ((h1o _ (by simp [hr1]) (by simp [hr2]) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans h2ta
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
    rw [hS3] at hr₃
    refine ⟨w₃, ?_⟩
    simp only [hcond, ↓reduceIte]
    exact ((hr₁.trans hr₂).trans hr₃).le (by simp; omega)
  · have hcond' : List.replicate (st.regs r1) true ≠ List.replicate (st.regs r2) true :=
      fun h => hcond (heq_iff.1 h)
    simp only [hcond', ↓reduceIte] at hr₁
    obtain ⟨w₂, S₂, hr₂, h2ta, h2a, h2o⟩ := moveB_run (M := compileProg code)
      (self := (p, .s3)) (next := (p, .s4)) (a := kAux .tmp) (b := kReg r1)
      (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
      c.reverse c.reverse [] w₁ S₁ (by simpa [cfg] using h1ta) (by simp [IsBitBlock]) rfl
    obtain ⟨w₃, S₃, hr₃, h3tb, h3b, h3o⟩ := moveB_run (M := compileProg code)
      (self := (p, .s4)) (next := (ne, .entry)) (a := kAux .tmp2) (b := kReg r2)
      (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
      c.reverse c.reverse [] w₂ S₂
      (by rw [h2o _ (by simp) (by simp)]; simpa [cfg] using h1tb)
      (by simp [IsBitBlock]) rfl
    have hS3 : S₃ = cfg st := by
      refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ ?_ ?_ ?_ ?_ h3tb ?_
      · exact (h3o _ (by simp) (by simp)).trans
          ((h2o _ (by simp) (by simp)).trans
            ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans (cfg_ss_ne st [] j hj)))
      · exact (h3o _ (by simp) (by simp)).trans
          ((h2o _ (by simp) (by simp)).trans
            ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · by_cases hr2 : r' = r2
        · subst hr2
          rw [h3b, h2o (kReg r') (by simp) (by simp [hd.symm]), h1b]
          simpa [cfg] using hceq2
        · by_cases hr1 : r' = r1
          · subst hr1
            rw [h3o (kReg r') (by simp) (by simp [hr2]), h2a, h1a]
            simpa [cfg] using hceq1
          · exact (h3o _ (by simp) (by simp [hr2])).trans
              ((h2o _ (by simp) (by simp [hr1])).trans
                ((h1o _ (by simp [hr1]) (by simp [hr2]) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
      · exact (h3o _ (by simp) (by simp)).trans h2ta
      · exact (h3o _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp) (by simp)).trans rfl))
    rw [hS3] at hr₃
    refine ⟨w₃, ?_⟩
    simp only [hcond, ↓reduceIte]
    exact ((hr₁.trans hr₂).trans hr₃).le (by simp; omega)

theorem exec_rdUnary {PC : Type} {code : PC → Instr PC} {p ok bad : PC} {r : Reg}
    (hc : code p = .rdUnary r ok bad) (st : MState) (w : Bool) :
    match st.inp.dropWhile id with
    | [] =>
        ∃ w', RunLe (compileProg code) (st.inp.length + 2)
          ⟨some (p, .entry), w, cfg st⟩
          ⟨some (bad, .entry), w',
            cfg { st.setReg r (st.regs r + GraphColoring.Transducer.ones st.inp) with inp := [] }⟩
    | _ :: rest =>
        ∃ w', RunLe (compileProg code) (st.inp.length + 2)
          ⟨some (p, .entry), w, cfg st⟩
          ⟨some (ok, .entry), w',
            cfg { st.setReg r (st.regs r + GraphColoring.Transducer.ones st.inp) with
              inp := rest }⟩ := by
  have hlen : GraphColoring.Transducer.ones st.inp ≤ st.inp.length := by
    have := GraphColoring.Transducer.length_split st.inp
    omega
  obtain ⟨w₁, S₁, hr₁, h1i, h1r, h1o⟩ := moveB_run (M := compileProg code)
    (self := (p, .entry)) (next := (p, .s1)) (a := kAux .inp) (b := kReg r)
    (d := GraphColoring.Transducer.dOne) (g := fun _ => true)
    (by simp [compileProg, hc, compileInstr]) (by simp)
    (List.replicate (GraphColoring.Transducer.ones st.inp) true)
    (List.replicate (GraphColoring.Transducer.ones st.inp) true)
    (st.inp.dropWhile id) w (cfg st)
    (by change st.inp = _; exact GraphColoring.Transducer.ones_split st.inp)
    (GraphColoring.Transducer.isBitBlock_ones _) (GraphColoring.Transducer.ends_dropWhile st.inp)
  have h1r' : S₁ (kReg r) =
      List.replicate (st.regs r + GraphColoring.Transducer.ones st.inp) true := by
    rw [h1r]
    simp only [cfg, List.map_replicate, List.reverse_replicate, ← List.replicate_add, Nat.add_comm]
  cases hd : st.inp.dropWhile id with
  | nil =>
    rw [hd] at h1i
    have hstep : Run (compileProg code) 1 ⟨some (p, .s1), w₁, S₁⟩
        ⟨some (bad, .entry), false, update S₁ (kAux .inp) []⟩ := by
      apply Run.single
      simp [compileProg, hc, compileInstr, TM2.stepAux, h1i]
    have heq : update S₁ (kAux .inp) [] =
        cfg { st.setReg r (st.regs r + GraphColoring.Transducer.ones st.inp) with inp := [] } := by
      refine cfg_ext
        (fun j hj => by
          rw [update_of_ne (by simp), h1o (K.ss j) (by simp) (by simp)]
          exact cfg_ss_ne st [] j hj)
        (by rw [update_of_ne (by simp), h1o (.ss .O) (by simp) (by simp)]; rfl)
        (fun r' => ?_) (by simp)
        (by rw [update_of_ne (by simp), h1o (kAux .acc) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .pay) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .out) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .tmp) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .tmp2) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .gb) (by simp) (by simp)]; rfl)
      by_cases hrr : r' = r
      · subst hrr; simp [MState.setReg, h1r']
      · simp [MState.setReg, hrr, h1o (kReg r') (by simp) (by simp [hrr]), cfg]
    rw [heq] at hstep
    exact ⟨false, (hr₁.trans hstep).le (by simp; omega)⟩
  | cons b rest =>
    rw [hd] at h1i
    have hstep : Run (compileProg code) 1 ⟨some (p, .s1), w₁, S₁⟩
        ⟨some (ok, .entry), true, update S₁ (kAux .inp) rest⟩ := by
      apply Run.single
      simp [compileProg, hc, compileInstr, TM2.stepAux, h1i]
    have heq : update S₁ (kAux .inp) rest =
        cfg { st.setReg r (st.regs r + GraphColoring.Transducer.ones st.inp) with
          inp := rest } := by
      refine cfg_ext
        (fun j hj => by
          rw [update_of_ne (by simp), h1o (K.ss j) (by simp) (by simp)]
          exact cfg_ss_ne st [] j hj)
        (by rw [update_of_ne (by simp), h1o (.ss .O) (by simp) (by simp)]; rfl)
        (fun r' => ?_) (by simp)
        (by rw [update_of_ne (by simp), h1o (kAux .acc) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .pay) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .out) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .tmp) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .tmp2) (by simp) (by simp)]; rfl)
        (by rw [update_of_ne (by simp), h1o (kAux .gb) (by simp) (by simp)]; rfl)
      by_cases hrr : r' = r
      · subst hrr; simp [MState.setReg, h1r']
      · simp [MState.setReg, hrr, h1o (kReg r') (by simp) (by simp [hrr]), cfg]
    rw [heq] at hstep
    exact ⟨true, (hr₁.trans hstep).le (by simp; omega)⟩

private theorem exec_inpEmpty {PC : Type} {code : PC → Instr PC} {p emp nonemp : PC}
    (hc : code p = .inpEmpty emp nonemp) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) 1
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (if st.inp.isEmpty then emp else nonemp, .entry), w', cfg st⟩ := by
  cases h : st.inp with
  | nil =>
    refine ⟨false, (Run.single ?_).le le_rfl⟩
    simp [compileProg, hc, compileInstr, TM2.stepAux, cfg, h]
  | cons b t =>
    refine ⟨true, (Run.single ?_).le le_rfl⟩
    simp [compileProg, hc, compileInstr, TM2.stepAux, cfg, h]

def countFalsePairs : List Bool → Bool → Option ℕ
  | [], false => some 0
  | [], true => none
  | true :: xs, s => countFalsePairs xs s
  | false :: xs, false => countFalsePairs xs true
  | false :: xs, true => (countFalsePairs xs false).map (· + 1)

theorem countFalsePairs_le (xs : List Bool) (s : Bool) (m : ℕ)
    (h : countFalsePairs xs s = some m) : m ≤ xs.length := by
  induction xs generalizing s m with
  | nil => cases s <;> simp only [countFalsePairs, Option.some.injEq, reduceCtorEq] at h; omega
  | cons b xs ih =>
    cases b <;> cases s
    · simp only [countFalsePairs] at h; exact Nat.le_succ_of_le (ih true m h)
    · simp only [countFalsePairs, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h; exact Nat.succ_le_succ (ih false k hk)
    · simp only [countFalsePairs] at h; exact Nat.le_succ_of_le (ih false m h)
    · simp only [countFalsePairs] at h; exact Nat.le_succ_of_le (ih true m h)

private theorem copyInpCount_loop {PC : Type} {code : PC → Instr PC} {p ok bad : PC} {regE : Reg}
    (hc : code p = .copyInpCount regE ok bad) :
    ∀ (xs : List Bool) (s : Bool) (accT : List Bool) (eCnt : ℕ) (v : Bool)
      (S : ∀ j, List (Γ j)),
      S (kAux .inp) = xs → S (kAux .tmp) = accT → S (kReg regE) = List.replicate eCnt true →
      match countFalsePairs xs s with
      | some m =>
          ∃ w' S', Run (compileProg code) (xs.length + 1)
            ⟨some (p, if s then .s1 else .entry), v, S⟩ ⟨some (p, .s2), w', S'⟩ ∧
            S' (kAux .inp) = [] ∧ S' (kAux .tmp) = xs.reverse ++ accT ∧
            S' (kReg regE) = List.replicate (eCnt + m) true ∧
            ∀ k, k ≠ kAux .inp → k ≠ kAux .tmp → k ≠ kReg regE → S' k = S k
      | none =>
          ∃ w' S', Run (compileProg code) (xs.length + 1)
            ⟨some (p, if s then .s1 else .entry), v, S⟩ ⟨some (bad, .entry), w', S'⟩ ∧
            S' (.ss .O) = S (.ss .O) := by
  intro xs
  induction xs with
  | nil =>
    intro s accT eCnt v S hI hT hE
    cases s with
    | false =>
      simp only [countFalsePairs, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]
      refine ⟨false, S, Run.single ?_, hI, by simp [hT], by simpa using hE, fun _ _ _ _ => rfl⟩
      simp [compileProg, hc, compileInstr, TM2.stepAux, hI]
    | true =>
      simp only [countFalsePairs, ↓reduceIte, List.length_nil, Nat.zero_add]
      refine ⟨false, S, Run.single ?_, rfl⟩
      simp [compileProg, hc, compileInstr, TM2.stepAux, hI]
  | cons b xs ih =>
    intro s accT eCnt v S hI hT hE
    cases b with
    | true =>
      cases s with
      | false =>
        let T := update (update S (kAux .inp) xs) (kAux .tmp) (true :: accT)
        have hstep : Run (compileProg code) 1 ⟨some (p, .entry), v, S⟩
            ⟨some (p, .entry), true, T⟩ := by
          apply Run.single
          simp [compileProg, hc, compileInstr, TM2.stepAux, hI, hT, T]
        have hrec := ih false (true :: accT) eCnt true T
          (by simp [T]) (by simp [T]) (by simp [T, hE])
        simp only [countFalsePairs, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        cases hcf : countFalsePairs xs false with
        | none =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hO⟩ := hrec
          exact ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), by simpa [T] using hO⟩
        | some m =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hi, ht, he, ho⟩ := hrec
          refine ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), hi, ?_, he, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using ht
          · intro k h1 h2 h3; rw [ho k h1 h2 h3]; simp [T, h1, h2]
      | true =>
        let T := update (update S (kAux .inp) xs) (kAux .tmp) (true :: accT)
        have hstep : Run (compileProg code) 1 ⟨some (p, .s1), v, S⟩
            ⟨some (p, .s1), true, T⟩ := by
          apply Run.single
          simp [compileProg, hc, compileInstr, TM2.stepAux, hI, hT, T]
        have hrec := ih true (true :: accT) eCnt true T
          (by simp [T]) (by simp [T]) (by simp [T, hE])
        simp only [countFalsePairs, ↓reduceIte] at hrec ⊢
        cases hcf : countFalsePairs xs true with
        | none =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hO⟩ := hrec
          exact ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), by simpa [T] using hO⟩
        | some m =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hi, ht, he, ho⟩ := hrec
          refine ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), hi, ?_, he, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using ht
          · intro k h1 h2 h3; rw [ho k h1 h2 h3]; simp [T, h1, h2]
    | false =>
      cases s with
      | false =>
        let T := update (update S (kAux .inp) xs) (kAux .tmp) (false :: accT)
        have hstep : Run (compileProg code) 1 ⟨some (p, .entry), v, S⟩
            ⟨some (p, .s1), false, T⟩ := by
          apply Run.single
          simp [compileProg, hc, compileInstr, TM2.stepAux, hI, hT, T]
        have hrec := ih true (false :: accT) eCnt false T
          (by simp [T]) (by simp [T]) (by simp [T, hE])
        simp only [countFalsePairs, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        cases hcf : countFalsePairs xs true with
        | none =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hO⟩ := hrec
          exact ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), by simpa [T] using hO⟩
        | some m =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hi, ht, he, ho⟩ := hrec
          refine ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), hi, ?_, he, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using ht
          · intro k h1 h2 h3; rw [ho k h1 h2 h3]; simp [T, h1, h2]
      | true =>
        let T := update (update (update S (kAux .inp) xs) (kAux .tmp) (false :: accT))
          (kReg regE) (true :: List.replicate eCnt true)
        have hstep : Run (compileProg code) 1 ⟨some (p, .s1), v, S⟩
            ⟨some (p, .entry), false, T⟩ := by
          apply Run.single
          simp [compileProg, hc, compileInstr, TM2.stepAux, hI, hT, hE, T]
        have hrec := ih false (false :: accT) (eCnt + 1) false T
          (by simp [T]) (by simp [T]) (by simp [T, List.replicate_succ])
        simp only [countFalsePairs, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        cases hcf : countFalsePairs xs false with
        | none =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hO⟩ := hrec
          simp only [Option.map_none]
          exact ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), by simpa [T] using hO⟩
        | some m =>
          rw [hcf] at hrec
          obtain ⟨w', S', hr, hi, ht, he, ho⟩ := hrec
          simp only [Option.map_some]
          refine ⟨w', S', (hstep.trans hr).of_eq (by simp; omega), hi, ?_, ?_, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using ht
          · rw [he]; congr 1; omega
          · intro k h1 h2 h3; rw [ho k h1 h2 h3]; simp [T, h1, h2, h3]

theorem exec_copyInpCount {PC : Type} {code : PC → Instr PC} {p ok bad : PC} {regE : Reg}
    (hc : code p = .copyInpCount regE ok bad) (st : MState) (w : Bool) :
    match countFalsePairs st.inp false with
    | some m =>
        ∃ w', RunLe (compileProg code) (2 * st.inp.length + 2)
          ⟨some (p, .entry), w, cfg st⟩
          ⟨some (ok, .entry), w', cfg (st.setReg regE (st.regs regE + m))⟩
    | none =>
        ∃ w' S', RunLe (compileProg code) (2 * st.inp.length + 2)
          ⟨some (p, .entry), w, cfg st⟩ ⟨some (bad, .entry), w', S'⟩ ∧
          S' (.ss .O) = [] := by
  have hloop := copyInpCount_loop hc st.inp false [] (st.regs regE) w (cfg st) rfl rfl rfl
  cases hcf : countFalsePairs st.inp false with
  | none =>
    rw [hcf] at hloop
    obtain ⟨w', S', hr, hO⟩ := hloop
    exact ⟨w', S', hr.le (by omega), hO⟩
  | some m =>
    rw [hcf] at hloop
    obtain ⟨w₁, S₁, hr₁, h1i, h1t, h1e, h1o⟩ := hloop
    obtain ⟨w₂, S₂, hr₂, h2t, h2i, h2o⟩ := moveB_run (M := compileProg code)
      (self := (p, .s2)) (next := (ok, .entry)) (a := kAux .tmp) (b := kAux .inp)
      (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
      st.inp.reverse st.inp.reverse [] w₁ S₁ (by simpa using h1t) (by simp [IsBitBlock]) rfl
    have heq : S₂ = cfg (st.setReg regE (st.regs regE + m)) := by
      refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ ?_ ?_ ?_ h2t ?_ ?_
      · exact (h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp)).trans (cfg_ss_ne st [] j hj))
      · exact (h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp)).trans rfl)
      · by_cases hrr : r' = regE
        · subst hrr
          rw [h2o (kReg r') (by simp) (by simp), h1e]
          simp [MState.setReg]
        · exact (h2o _ (by simp) (by simp)).trans
            ((h1o _ (by simp) (by simp) (by simp [hrr])).trans
              (by simp [MState.setReg, hrr, cfg]))
      · simpa [MState.setReg, h1i] using h2i
      · exact (h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp)).trans rfl)
      · exact (h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp)).trans rfl)
      · exact (h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp)).trans rfl)
      · exact (h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp)).trans rfl)
      · exact (h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp) (by simp) (by simp)).trans rfl)
    rw [heq] at hr₂
    exact ⟨w₂, (hr₁.trans hr₂).le (by simp; omega)⟩

private theorem embed_unY {PC : Type} {code : PC → Instr PC} {p next : PC}
    {scale offX offY : ℕ} (hc : code p = .emitPair scale offX offY next) :
    Embeds embSS (fun l => if l = .done then (p, .s2) else (p, .unY l))
      (UnaryNat.prog false) (compileProg code) := by
  intro l
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · exact Or.inl (by simp [h, compileProg, hc, compileInstr])

private theorem embed_unX {PC : Type} {code : PC → Instr PC} {p next : PC}
    {scale offX offY : ℕ} (hc : code p = .emitPair scale offX offY next) :
    Embeds embSS (fun l => if l = .done then (p, .s4) else (p, .unX l))
      (UnaryNat.prog true) (compileProg code) := by
  intro l
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · exact Or.inl (by simp [h, compileProg, hc, compileInstr])

private theorem embed_unK {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .emitK r next) :
    Embeds embSS (fun l => if l = .done then (p, .s1) else (p, .unK l))
      (UnaryNat.prog false) (compileProg code) := by
  intro l
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · exact Or.inl (by simp [h, compileProg, hc, compileInstr])

private theorem agree_ss {U : ∀ k : EmitSS.K, List (EmitSS.Γ k)} {S : ∀ k : K, List (Γ k)}
    (h : Agree embSS U S) (k : EmitSS.K) : S (.ss k) = U k := by
  have hk := h k
  change S (.ss k) = (U k).map id at hk
  simpa using hk

private theorem frame_own {S T : ∀ k : K, List (Γ k)} (h : Frame embSS S T) (o : Own) :
    T (.own o) = S (.own o) :=
  h (.own o) (fun _ hk => by cases hk)

private theorem exec_emitPair {PC : Type} {code : PC → Instr PC} {p next : PC}
    {scale offX offY : ℕ} (hc : code p = .emitPair scale offX offY next)
    (st : MState) (w : Bool) :
    let vx := scale * st.regs .rX + offX
    let vy := scale * st.regs .rY + offY
    ∃ w', RunLe (compileProg code) (720 * (vx + vy) + st.regs .rX + st.regs .rY + 700)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w',
        cfg { (st.setReg .rX 0).setReg .rY 0 with
          acc := (delimit (bitEncode (vx, vy))).reverse ++ st.acc }⟩ := by
  intro vx vy
  -- 1. Move rY * scale to .ss .A
  obtain ⟨w₁, S₁, hr₁, h1y, h1a, h1o⟩ := moveMul_run (M := compileProg code)
    (self := (p, .entry)) (next := (p, .s1)) (src := kReg .rY) (dst := .ss .A)
    (a := EmitSS.U) (m := scale) (by simp [compileProg, hc, compileInstr]) (by simp)
    (st.regs .rY) w (cfg st) (List.replicate (st.regs .rY) true) rfl (by simp)
  -- 2. Add offY to .ss .A
  let S₂ := update S₁ (.ss .A) (List.replicate offY EmitSS.U ++ S₁ (.ss .A))
  have hr₂ : Run (compileProg code) 1 ⟨some (p, .s1), w₁, S₁⟩
      ⟨some (p, .unY (.emit .hv)), w₁, S₂⟩ := by
    apply Run.single
    simp [compileProg, hc, compileInstr, stepAux_pushList, List.reverse_replicate,
      TM2.stepAux, S₂]
  have h2A : S₂ (.ss .A) = cnt EmitSS.U vy := by
    simp only [S₂, update_self, h1a, cfg, List.append_nil, ← List.replicate_add, vy, cnt]
    congr 1; omega
  -- 3. UnaryNat false on vy
  have hAg1 : Agree embSS (fun k => S₂ (.ss k)) S₂ := fun k => by
    change S₂ (.ss k) = (S₂ (.ss k)).map id; simp
  obtain ⟨w₃', U₃, hu₃, h3o, h3a, h3h, h3t, h3x, h3f⟩ := UnaryNat.run_raw vy [] w₁
    (fun k => S₂ (.ss k)) h2A
    (by rw [show S₂ (.ss .H) = S₁ (.ss .H) from by simp [S₂],
      h1o (.ss .H) (by simp) (by simp)]; rfl)
    (by rw [show S₂ (.ss .T) = S₁ (.ss .T) from by simp [S₂],
      h1o (.ss .T) (by simp) (by simp)]; rfl)
    (by rw [show S₂ (.ss .O) = S₁ (.ss .O) from by simp [S₂],
      h1o (.ss .O) (by simp) (by simp)]; rfl)
    (by rw [show S₂ (.ss .X) = S₁ (.ss .X) from by simp [S₂],
      h1o (.ss .X) (by simp) (by simp)]; rfl)
  let fY : UnaryNat.Lab → PC × SubLab := fun l => if l = .done then (p, .s2) else (p, .unY l)
  obtain ⟨S₃, hr₃, h3ag, h3o'⟩ := runLe_embed (M' := compileProg code) fY (embed_unY hc) hu₃ hAg1
  change RunLe (compileProg code) (710 * vy + 306)
    ⟨some (p, .unY (.emit .hv)), w₁, S₂⟩ ⟨some (p, .s2), w₃', S₃⟩ at hr₃
  have h3O : S₃ (.ss .O) = Computability.encodeNat vy := by
    rw [agree_ss h3ag .O, h3o, List.append_nil]
  have h3ss : ∀ k, k ≠ EmitSS.K.O → S₃ (.ss k) = [] := by
    intro k hk
    rw [agree_ss h3ag k]
    by_cases hA : k = .A
    · subst hA; exact h3a
    by_cases hH : k = .H
    · subst hH; exact h3h
    by_cases hT : k = .T
    · subst hT; exact h3t
    by_cases hX : k = .X
    · subst hX; exact h3x
    rw [h3f k hA hH hT hk hX, show S₂ (.ss k) = S₁ (.ss k) from by simp [S₂, hA],
      h1o (.ss k) (by simp) (by simp [hA])]
    exact cfg_ss_ne st [] k hk
  have h3own : ∀ o, S₃ (.own o) = S₂ (.own o) := frame_own h3o'
  -- 4. Move rX * scale to .ss .A
  have h3rX : S₃ (kReg .rX) = List.replicate (st.regs .rX) true := by
    rw [h3own, show S₂ (kReg .rX) = S₁ (kReg .rX) from by simp [S₂]]
    rw [h1o (kReg .rX) (by simp) (by simp)]; rfl
  obtain ⟨w₄, S₄, hr₄, h4x, h4a, h4o⟩ := moveMul_run (M := compileProg code)
    (self := (p, .s2)) (next := (p, .s3)) (src := kReg .rX) (dst := .ss .A)
    (a := EmitSS.U) (m := scale) (by simp [compileProg, hc, compileInstr]) (by simp)
    (st.regs .rX) w₃' S₃ (List.replicate (st.regs .rX) true) h3rX (by simp)
  -- 5. Add offX to .ss .A
  let S₅ := update S₄ (.ss .A) (List.replicate offX EmitSS.U ++ S₄ (.ss .A))
  have hr₅ : Run (compileProg code) 1 ⟨some (p, .s3), w₄, S₄⟩
      ⟨some (p, .unX (.emit .hv)), w₄, S₅⟩ := by
    apply Run.single
    simp [compileProg, hc, compileInstr, stepAux_pushList, List.reverse_replicate,
      TM2.stepAux, S₅]
  have h5A : S₅ (.ss .A) = cnt EmitSS.U vx := by
    simp only [S₅, update_self, h4a, h3ss .A (by simp), List.append_nil, ← List.replicate_add,
      vx, cnt]
    congr 1; omega
  -- 6. UnaryNat true on vx
  have hAg2 : Agree embSS (fun k => S₅ (.ss k)) S₅ := fun k => by
    change S₅ (.ss k) = (S₅ (.ss k)).map id; simp
  obtain ⟨U₆, hu₆, h6o, h6a, h6h, h6t, h6f⟩ := UnaryNat.run_framed vx
    (Computability.encodeNat vy) w₄ (fun k => S₅ (.ss k)) h5A
    (by rw [show S₅ (.ss .H) = S₄ (.ss .H) from by simp [S₅],
      h4o (.ss .H) (by simp) (by simp)]; exact h3ss .H (by simp))
    (by rw [show S₅ (.ss .T) = S₄ (.ss .T) from by simp [S₅],
      h4o (.ss .T) (by simp) (by simp)]; exact h3ss .T (by simp))
    (by rw [show S₅ (.ss .O) = S₄ (.ss .O) from by simp [S₅],
      h4o (.ss .O) (by simp) (by simp)]; exact h3O)
  let fX : UnaryNat.Lab → PC × SubLab := fun l => if l = .done then (p, .s4) else (p, .unX l)
  obtain ⟨S₆, hr₆, h6ag, h6o'⟩ := runLe_embed (M' := compileProg code) fX (embed_unX hc) hu₆ hAg2
  change RunLe (compileProg code) (708 * vx + 304)
    ⟨some (p, .unX (.emit .hv)), w₄, S₅⟩ ⟨some (p, .s4), false, S₆⟩ at hr₆
  have h6O : S₆ (.ss .O) = bitEncode (vx, vy) := by
    rw [agree_ss h6ag .O, h6o]; rfl
  have h6ss : ∀ k, k ≠ EmitSS.K.O → S₆ (.ss k) = [] := by
    intro k hk
    rw [agree_ss h6ag k]
    by_cases hA : k = .A
    · subst hA; exact h6a
    by_cases hH : k = .H
    · subst hH; exact h6h
    by_cases hT : k = .T
    · subst hT; exact h6t
    rw [h6f k hA hH hT hk, show S₅ (.ss k) = S₄ (.ss k) from by simp [S₅, hA],
      h4o (.ss k) (by simp) (by simp [hA])]
    exact h3ss k hk
  have h6own : ∀ o, S₆ (.own o) = S₅ (.own o) := frame_own h6o'
  -- 7. emitFrame .ss .O -> acc
  obtain ⟨S₇, hr₇, h7o, h7acc, h7f⟩ := emitFrame_run (M := compileProg code)
    (a := .ss .O) (b := kAux .acc) (d := some) (g := id)
    (self := (p, .s4)) (next := (next, .entry))
    (by simp [compileProg, hc, compileInstr]) (by simp) id (fun _ => rfl)
    (bitEncode (vx, vy)) [] false S₆ rfl (by simpa using h6O)
  have h7eq : S₇ = cfg { (st.setReg .rX 0).setReg .rY 0 with
      acc := (delimit (bitEncode (vx, vy))).reverse ++ st.acc } := by
    refine cfg_ext (fun j hj => (h7f _ (by simp [hj]) (by simp)).trans (h6ss j hj)) h7o
      (fun r' => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h7f _ (by simp) (by simp), h6own]
      by_cases hry : r' = .rY
      · subst hry
        simp only [MState.setReg, update_self, List.replicate_zero]
        rw [show S₅ (kReg .rY) = S₄ (kReg .rY) from by simp [S₅],
          h4o _ (by simp) (by simp), h3own, show S₂ (kReg .rY) = S₁ (kReg .rY) from by simp [S₂],
          h1y]
      · by_cases hrx : r' = .rX
        · subst hrx
          simp only [MState.setReg, update_of_ne (show Reg.rX ≠ .rY by decide), update_self,
            List.replicate_zero]
          rw [show S₅ (kReg .rX) = S₄ (kReg .rX) from by simp [S₅], h4x]
        · simp only [MState.setReg, update_of_ne hry, update_of_ne hrx]
          rw [show S₅ (kReg r') = S₄ (kReg r') from by simp [S₅],
            h4o _ (by simp [hrx]) (by simp), h3own,
            show S₂ (kReg r') = S₁ (kReg r') from by simp [S₂],
            h1o _ (by simp [hry]) (by simp)]; rfl
    · rw [h7f _ (by simp) (by simp), h6own, show S₅ _ = S₄ _ from by simp [S₅],
        h4o _ (by simp) (by simp), h3own, show S₂ _ = S₁ _ from by simp [S₂],
        h1o _ (by simp) (by simp)]; rfl
    · rw [h7acc, h6own, show S₅ _ = S₄ _ from by simp [S₅],
        h4o _ (by simp) (by simp), h3own, show S₂ _ = S₁ _ from by simp [S₂],
        h1o _ (by simp) (by simp)]; simp [cfg]
    · rw [h7f _ (by simp) (by simp), h6own, show S₅ _ = S₄ _ from by simp [S₅],
        h4o _ (by simp) (by simp), h3own, show S₂ _ = S₁ _ from by simp [S₂],
        h1o _ (by simp) (by simp)]; rfl
    · rw [h7f _ (by simp) (by simp), h6own, show S₅ _ = S₄ _ from by simp [S₅],
        h4o _ (by simp) (by simp), h3own, show S₂ _ = S₁ _ from by simp [S₂],
        h1o _ (by simp) (by simp)]; rfl
    · rw [h7f _ (by simp) (by simp), h6own, show S₅ _ = S₄ _ from by simp [S₅],
        h4o _ (by simp) (by simp), h3own, show S₂ _ = S₁ _ from by simp [S₂],
        h1o _ (by simp) (by simp)]; rfl
    · rw [h7f _ (by simp) (by simp), h6own, show S₅ _ = S₄ _ from by simp [S₅],
        h4o _ (by simp) (by simp), h3own, show S₂ _ = S₁ _ from by simp [S₂],
        h1o _ (by simp) (by simp)]; rfl
    · rw [h7f _ (by simp) (by simp), h6own, show S₅ _ = S₄ _ from by simp [S₅],
        h4o _ (by simp) (by simp), h3own, show S₂ _ = S₁ _ from by simp [S₂],
        h1o _ (by simp) (by simp)]; rfl
  rw [h7eq] at hr₇
  have hlen : (bitEncode (vx, vy)).length ≤ 2 * vx + vy + 5 := by
    change (delimit (Computability.encodeNat vx) ++ Computability.encodeNat vy).length ≤ _
    have h1 := EmitSS.encodeNat_length_le vx
    have h2 := EmitSS.encodeNat_length_le vy
    simp only [List.length_append, length_delimit]
    omega
  refine ⟨false, (((((((hr₁.le le_rfl).trans (hr₂.le le_rfl)).trans hr₃).trans
    (hr₄.le le_rfl)).trans (hr₅.le le_rfl)).trans hr₆).trans (hr₇.le le_rfl)).mono (by omega)⟩

private theorem exec_flushList {PC : Type} {code : PC → Instr PC} {p next : PC}
    (hc : code p = .flushList next) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) (4 * st.acc.length + 4)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w',
        cfg { st with acc := [], out := delimit st.acc.reverse ++ st.out }⟩ := by
  obtain ⟨w₁, S₁, hr₁, h1a, h1p, h1o⟩ := moveB_run (M := compileProg code)
    (self := (p, .entry)) (next := (p, .s1)) (a := kAux .acc) (b := kAux .pay)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    st.acc st.acc [] w (cfg st) (by simp [cfg]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, hr₂, h2p, h2a, h2o⟩ := emitFrame_run (M := compileProg code)
    (a := kAux .pay) (b := kAux .acc) (d := some) (g := id)
    (self := (p, .s1)) (next := (p, .s2))
    (by simp [compileProg, hc, compileInstr]) (by simp) id (fun _ => rfl)
    st.acc.reverse [] w₁ S₁ rfl (by simpa [cfg] using h1p)
  obtain ⟨w₃, S₃, hr₃, h3a, h3o, h3f⟩ := moveB_run (M := compileProg code)
    (self := (p, .s2)) (next := (next, .entry)) (a := kAux .acc) (b := kAux .out)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    (delimit st.acc.reverse).reverse (delimit st.acc.reverse).reverse [] false S₂
    (by simpa [h1a] using h2a) (by simp [IsBitBlock]) rfl
  have heq : S₃ = cfg { st with acc := [], out := delimit st.acc.reverse ++ st.out } := by
    refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ h3a ?_ ?_ ?_ ?_ ?_
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans (cfg_ss_ne st [] j hj)))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · exact (h3f _ (by simp) (by simp)).trans h2p
    · rw [h3o, h2o _ (by simp) (by simp), h1o _ (by simp) (by simp)]
      simp [cfg]
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
  rw [heq] at hr₃
  exact ⟨w₃, ((hr₁.trans hr₂).trans hr₃).le (by simp [length_delimit]; omega)⟩

private theorem emitGenes_loop {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .emitGenes r next) (m : ℕ) :
    ∀ (v : Bool) (S : ∀ j, List (Γ j)) (pay : List Bool),
      S (kReg r) = List.replicate m true → S (kAux .pay) = pay →
      ∃ S', Run (compileProg code) (m + 1) ⟨some (p, .entry), v, S⟩ ⟨some (p, .s1), false, S'⟩ ∧
        S' (kReg r) = [] ∧
        S' (kAux .pay) = bitEncode (List.replicate m true) ++ pay ∧
        ∀ k, k ≠ kReg r → k ≠ kAux .pay → S' k = S k := by
  induction m with
  | zero =>
    intro v S pay hr hp
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    refine ⟨S, Run.single ?_, hr, by simpa [hnil] using hp, fun _ _ _ => rfl⟩
    simp [compileProg, hc, compileInstr, TM2.stepAux, hr]
  | succ m ih =>
    intro v S pay hr hp
    let T := update (update S (kReg r) (List.replicate m true))
      (kAux .pay) (true :: true :: false :: pay)
    have hstep : Run (compileProg code) 1 ⟨some (p, .entry), v, S⟩
        ⟨some (p, .entry), true, T⟩ := by
      apply Run.single
      simp [compileProg, hc, compileInstr, TM2.stepAux, hr, hp, List.replicate_succ, T]
    obtain ⟨U, hrec, h1, h2, h3⟩ := ih true T (true :: true :: false :: pay)
      (by simp [T]) (by simp [T])
    refine ⟨U, (hstep.trans hrec).of_eq (by omega), h1, ?_, ?_⟩
    · rw [h2]
      have hrep : bitEncode (List.replicate (m + 1) true) =
          bitEncode (List.replicate m true) ++ [true, true, false] := by
        rw [List.replicate_succ']
        change ((((List.replicate m true ++ [true]).map bitEncode).map delimit).flatten) =
          (((List.replicate m true).map bitEncode).map delimit).flatten ++ [true, true, false]
        simp [List.map_append, List.flatten_append]
        rfl
      rw [hrep, List.append_assoc]; rfl
    · intro k hk1 hk2; rw [h3 k hk1 hk2]; simp [T, hk1, hk2]

private theorem exec_emitGenes {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .emitGenes r next) (st : MState) (hacc : st.acc = []) (w : Bool) :
    ∃ w', RunLe (compileProg code) (10 * st.regs r + 4)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w',
        cfg { st.setReg r 0 with
          out := delimit (bitEncode (List.replicate (st.regs r) true)) ++ st.out }⟩ := by
  obtain ⟨S₁, hr₁, h1r, h1p, h1o⟩ := emitGenes_loop hc (st.regs r) w (cfg st) [] rfl rfl
  have h1p' : S₁ (kAux .pay) = bitEncode (List.replicate (st.regs r) true) := by simpa using h1p
  have hlen : (bitEncode (List.replicate (st.regs r) true)).length = 3 * st.regs r := by
    induction st.regs r with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ]
      change (delimit [true] ++ bitEncode (List.replicate m true)).length = _
      simp [delimit, ih]; omega
  obtain ⟨S₂, hr₂, h2p, h2a, h2o⟩ := emitFrame_run (M := compileProg code)
    (a := kAux .pay) (b := kAux .acc) (d := some) (g := id)
    (self := (p, .s1)) (next := (p, .s2))
    (by simp [compileProg, hc, compileInstr]) (by simp) id (fun _ => rfl)
    (bitEncode (List.replicate (st.regs r) true)) [] false S₁ rfl (by simpa using h1p')
  have h2a' : S₂ (kAux .acc) =
      (delimit (bitEncode (List.replicate (st.regs r) true))).reverse := by
    rw [h2a, h1o _ (by simp) (by simp)]; simp [cfg, hacc]
  obtain ⟨w₃, S₃, hr₃, h3a, h3o, h3f⟩ := moveB_run (M := compileProg code)
    (self := (p, .s2)) (next := (next, .entry)) (a := kAux .acc) (b := kAux .out)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    (delimit (bitEncode (List.replicate (st.regs r) true))).reverse
    (delimit (bitEncode (List.replicate (st.regs r) true))).reverse [] false S₂
    (by simpa using h2a') (by simp [IsBitBlock]) rfl
  have heq : S₃ = cfg { st.setReg r 0 with
      out := delimit (bitEncode (List.replicate (st.regs r) true)) ++ st.out } := by
    refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans (cfg_ss_ne st [] j hj)))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · by_cases hrr : r' = r
      · subst hrr
        rw [h3f _ (by simp) (by simp), h2o _ (by simp) (by simp), h1r]
        simp [MState.setReg]
      · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
          ((h1o _ (by simp [hrr]) (by simp)).trans (by simp [MState.setReg, hrr, cfg])))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · rw [h3a]; exact hacc.symm
    · exact (h3f _ (by simp) (by simp)).trans h2p
    · rw [h3o, h2o _ (by simp) (by simp), h1o _ (by simp) (by simp)]
      simp [cfg]
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
    · exact (h3f _ (by simp) (by simp)).trans ((h2o _ (by simp) (by simp)).trans
        ((h1o _ (by simp) (by simp)).trans rfl))
  rw [heq] at hr₃
  exact ⟨w₃, ((hr₁.trans hr₂).trans hr₃).le (by simp [length_delimit, hlen]; omega)⟩

private theorem exec_emitK {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .emitK r next) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) (715 * st.regs r + 320)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w',
        cfg { st.setReg r 0 with out := bitEncode (st.regs r) ++ st.out }⟩ := by
  obtain ⟨w₁, S₁, hr₁, h1r, h1a, h1o⟩ := moveMul_run (M := compileProg code)
    (self := (p, .entry)) (next := (p, .unK (.emit .hv))) (src := kReg r) (dst := .ss .A)
    (a := EmitSS.U) (m := 1) (by simp [compileProg, hc, compileInstr]) (by simp)
    (st.regs r) w (cfg st) (List.replicate (st.regs r) true) rfl (by simp)
  have h1A : S₁ (.ss .A) = cnt EmitSS.U (st.regs r) := by
    simpa [cfg, cnt] using h1a
  have hAg : Agree embSS (fun k => S₁ (.ss k)) S₁ := fun k => by
    change S₁ (.ss k) = (S₁ (.ss k)).map id; simp
  obtain ⟨w₂', U₂, hu₂, h2o, h2a, h2h, h2t, h2x, h2f⟩ := UnaryNat.run_raw (st.regs r) [] w₁
    (fun k => S₁ (.ss k)) h1A
    (by rw [h1o (.ss .H) (by simp) (by simp)]; rfl)
    (by rw [h1o (.ss .T) (by simp) (by simp)]; rfl)
    (by rw [h1o (.ss .O) (by simp) (by simp)]; rfl)
    (by rw [h1o (.ss .X) (by simp) (by simp)]; rfl)
  let fK : UnaryNat.Lab → PC × SubLab := fun l => if l = .done then (p, .s1) else (p, .unK l)
  obtain ⟨S₂, hr₂, h2ag, h2o'⟩ := runLe_embed (M' := compileProg code) fK (embed_unK hc) hu₂ hAg
  change RunLe (compileProg code) (710 * st.regs r + 306)
    ⟨some (p, .unK (.emit .hv)), w₁, S₁⟩ ⟨some (p, .s1), w₂', S₂⟩ at hr₂
  have h2O : S₂ (.ss .O) = bitEncode (st.regs r) := by
    rw [agree_ss h2ag .O, h2o, List.append_nil, BinaryNatEncoding.bitEncode_nat]
  have h2ss : ∀ k, k ≠ EmitSS.K.O → S₂ (.ss k) = [] := by
    intro k hk
    rw [agree_ss h2ag k]
    by_cases hA : k = .A
    · subst hA; exact h2a
    by_cases hH : k = .H
    · subst hH; exact h2h
    by_cases hT : k = .T
    · subst hT; exact h2t
    by_cases hX : k = .X
    · subst hX; exact h2x
    rw [h2f k hA hH hT hk hX, h1o (.ss k) (by simp) (by simp [hA])]
    exact cfg_ss_ne st [] k hk
  have h2own : ∀ o, S₂ (.own o) = S₁ (.own o) := frame_own h2o'
  obtain ⟨w₃, S₃, hr₃, h3O, h3t, h3f⟩ := moveB_run (M := compileProg code)
    (self := (p, .s1)) (next := (p, .s2)) (a := .ss .O) (b := kAux .tmp)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    (bitEncode (st.regs r)) (bitEncode (st.regs r)) [] w₂' S₂ (by simpa using h2O)
    (by simp [IsBitBlock]) rfl
  obtain ⟨w₄, S₄, hr₄, h4t, h4o, h4f⟩ := moveB_run (M := compileProg code)
    (self := (p, .s2)) (next := (next, .entry)) (a := kAux .tmp) (b := kAux .out)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    (bitEncode (st.regs r)).reverse (bitEncode (st.regs r)).reverse [] w₃ S₃
    (by rw [h3t, h2own, h1o (kAux .tmp) (by simp) (by simp)]; simp [cfg])
    (by simp [IsBitBlock]) rfl
  have heq : S₄ = cfg { st.setReg r 0 with out := bitEncode (st.regs r) ++ st.out } := by
    refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ ?_ ?_ ?_ h4t ?_ ?_
    · exact (h4f _ (by simp) (by simp)).trans ((h3f _ (by simp [hj]) (by simp)).trans
        (h2ss j hj))
    · exact (h4f _ (by simp) (by simp)).trans h3O
    · rw [h4f _ (by simp) (by simp), h3f _ (by simp) (by simp), h2own]
      by_cases hrr : r' = r
      · subst hrr; simp [MState.setReg, h1r]
      · simp [MState.setReg, hrr, h1o (kReg r') (by simp [hrr]) (by simp), cfg]
    · exact (h4f _ (by simp) (by simp)).trans ((h3f _ (by simp) (by simp)).trans
        ((h2own _).trans ((h1o _ (by simp) (by simp)).trans rfl)))
    · exact (h4f _ (by simp) (by simp)).trans ((h3f _ (by simp) (by simp)).trans
        ((h2own _).trans ((h1o _ (by simp) (by simp)).trans rfl)))
    · exact (h4f _ (by simp) (by simp)).trans ((h3f _ (by simp) (by simp)).trans
        ((h2own _).trans ((h1o _ (by simp) (by simp)).trans rfl)))
    · rw [h4o, h3f _ (by simp) (by simp), h2own, h1o (kAux .out) (by simp) (by simp)]
      simp [cfg]
    · exact (h4f _ (by simp) (by simp)).trans ((h3f _ (by simp) (by simp)).trans
        ((h2own _).trans ((h1o _ (by simp) (by simp)).trans rfl)))
    · exact (h4f _ (by simp) (by simp)).trans ((h3f _ (by simp) (by simp)).trans
        ((h2own _).trans ((h1o _ (by simp) (by simp)).trans rfl)))
  rw [heq] at hr₄
  have hlen : (bitEncode (st.regs r)).length ≤ st.regs r := by
    rw [BinaryNatEncoding.bitEncode_nat]; exact EmitSS.encodeNat_length_le (st.regs r)
  refine ⟨w₄, ((((hr₁.le le_rfl).trans hr₂).trans (hr₃.le le_rfl)).trans (hr₄.le le_rfl)).mono
    (by simp only [List.length_reverse]; omega)⟩

theorem exec_finishOut {PC : Type} {code : PC → Instr PC} {p next : PC}
    (hc : code p = .finishOut next) (st : MState) (w : Bool) :
    ∃ w', RunLe (compileProg code) (2 * st.out.length + 2)
      ⟨some (p, .entry), w, cfg st⟩
      ⟨some (next, .entry), w', cfg { st with out := [] } st.out⟩ := by
  obtain ⟨w₁, S₁, hr₁, h1o, h1t, h1f⟩ := moveB_run (M := compileProg code)
    (self := (p, .entry)) (next := (p, .s1)) (a := kAux .out) (b := kAux .tmp)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    st.out st.out [] w (cfg st) (by simp [cfg]) (by simp [IsBitBlock]) rfl
  obtain ⟨w₂, S₂, hr₂, h2t, h2O, h2f⟩ := moveB_run (M := compileProg code)
    (self := (p, .s1)) (next := (next, .entry)) (a := kAux .tmp) (b := .ss .O)
    (d := some) (g := id) (by simp [compileProg, hc, compileInstr]) (by simp)
    st.out.reverse st.out.reverse [] w₁ S₁ (by simpa [cfg] using h1t) (by simp [IsBitBlock]) rfl
  have heq : S₂ = cfg { st with out := [] } st.out := by
    refine cfg_ext (fun j hj => ?_) ?_ (fun r' => ?_) ?_ ?_ ?_ ?_ h2t ?_ ?_
    · exact (h2f _ (by simp) (by simp [hj])).trans
        ((h1f _ (by simp) (by simp)).trans (cfg_ss_ne st [] j hj))
    · rw [h2O, h1f _ (by simp) (by simp)]; simp [cfg]
    · exact (h2f _ (by simp) (by simp)).trans ((h1f _ (by simp) (by simp)).trans rfl)
    · exact (h2f _ (by simp) (by simp)).trans ((h1f _ (by simp) (by simp)).trans rfl)
    · exact (h2f _ (by simp) (by simp)).trans ((h1f _ (by simp) (by simp)).trans rfl)
    · exact (h2f _ (by simp) (by simp)).trans ((h1f _ (by simp) (by simp)).trans rfl)
    · exact (h2f _ (by simp) (by simp)).trans h1o
    · exact (h2f _ (by simp) (by simp)).trans ((h1f _ (by simp) (by simp)).trans rfl)
    · exact (h2f _ (by simp) (by simp)).trans ((h1f _ (by simp) (by simp)).trans rfl)
  rw [heq] at hr₂
  exact ⟨w₂, (hr₁.trans hr₂).le (by simp; omega)⟩

-- ### Compositional `Runs` interface (hiding garbage and flag)

def Runs {PC : Type} (code : PC → Instr PC) (t : ℕ)
    (p : PC) (regs : Reg → ℕ) (inp acc out : List Bool)
    (q : PC) (regs' : Reg → ℕ) (inp' acc' out' : List Bool) : Prop :=
  ∀ w g, ∃ w' g', RunLe (compileProg code) t
    ⟨some (p, .entry), w, cfg ⟨regs, inp, acc, out, g⟩⟩
    ⟨some (q, .entry), w', cfg ⟨regs', inp', acc', out', g'⟩⟩

theorem Runs.trans {PC : Type} {code : PC → Instr PC} {t₁ t₂ : ℕ}
    {p q r : PC} {R₁ R₂ R₃ : Reg → ℕ} {i₁ i₂ i₃ a₁ a₂ a₃ o₁ o₂ o₃ : List Bool}
    (h₁ : Runs code t₁ p R₁ i₁ a₁ o₁ q R₂ i₂ a₂ o₂)
    (h₂ : Runs code t₂ q R₂ i₂ a₂ o₂ r R₃ i₃ a₃ o₃) :
    Runs code (t₁ + t₂) p R₁ i₁ a₁ o₁ r R₃ i₃ a₃ o₃ := by
  intro w g
  obtain ⟨w₁, g₁, r₁⟩ := h₁ w g
  obtain ⟨w₂, g₂, r₂⟩ := h₂ w₁ g₁
  exact ⟨w₂, g₂, r₁.trans r₂⟩

theorem Runs.mono {PC : Type} {code : PC → Instr PC} {t₁ t₂ : ℕ}
    {p q : PC} {R₁ R₂ : Reg → ℕ} {i₁ i₂ a₁ a₂ o₁ o₂ : List Bool}
    (h : Runs code t₁ p R₁ i₁ a₁ o₁ q R₂ i₂ a₂ o₂) (hle : t₁ ≤ t₂) :
    Runs code t₂ p R₁ i₁ a₁ o₁ q R₂ i₂ a₂ o₂ := by
  intro w g
  obtain ⟨w', g', r⟩ := h w g
  exact ⟨w', g', r.mono hle⟩

theorem Runs.refl {PC : Type} {code : PC → Instr PC}
    (p : PC) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code 0 p R i a o p R i a o :=
  fun w g => ⟨w, g, ⟨0, Nat.zero_le _, rfl⟩⟩

theorem runs_clear {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .clear r next) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code (R r + 1) p R i a o next (update R r 0) i a o :=
  fun w g => exec_clear hc ⟨R, i, a, o, g⟩ w

theorem runs_addConst {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg} {k : ℕ}
    (hc : code p = .addConst r k next) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code 1 p R i a o next (update R r (R r + k)) i a o :=
  fun w g => ⟨w, g, exec_addConst hc ⟨R, i, a, o, g⟩ w⟩

theorem runs_subConst {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg} {k : ℕ}
    (hc : code p = .subConst r k next) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code 1 p R i a o next (update R r (R r - k)) i a o := by
  intro w g
  obtain ⟨w', hr⟩ := exec_subConst hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem runs_addMul {PC : Type} {code : PC → Instr PC} {p next : PC}
    {dst src : Reg} {k : ℕ} {hd : dst ≠ src}
    (hc : code p = .addMul dst src k hd next) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code (2 * R src + 2) p R i a o next (update R dst (R dst + k * R src)) i a o := by
  intro w g
  obtain ⟨w', hr⟩ := exec_addMul hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem runs_dec_pos {PC : Type} {code : PC → Instr PC} {p nz z : PC} {r : Reg}
    (hc : code p = .dec r nz z) (R : Reg → ℕ) (m : ℕ) (hm : R r = m + 1) (i a o : List Bool) :
    Runs code 1 p R i a o nz (update R r m) i a o :=
  fun w g => ⟨true, g, exec_dec_pos hc ⟨R, i, a, o, g⟩ m hm w⟩

theorem runs_dec_zero {PC : Type} {code : PC → Instr PC} {p nz z : PC} {r : Reg}
    (hc : code p = .dec r nz z) (R : Reg → ℕ) (hm : R r = 0) (i a o : List Bool) :
    Runs code 1 p R i a o z R i a o :=
  fun w g => ⟨false, g, exec_dec_zero hc ⟨R, i, a, o, g⟩ hm w⟩

theorem runs_isZero {PC : Type} {code : PC → Instr PC} {p z nz : PC} {r : Reg}
    (hc : code p = .isZero r z nz) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code 1 p R i a o (if R r = 0 then z else nz) R i a o := by
  intro w g
  obtain ⟨w', hr⟩ := exec_isZero hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem runs_cmpEq {PC : Type} {code : PC → Instr PC} {p eq ne : PC}
    {r1 r2 : Reg} {hd : r1 ≠ r2}
    (hc : code p = .cmpEq r1 r2 hd eq ne) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code (3 * R r1 + 3) p R i a o (if R r1 = R r2 then eq else ne) R i a o := by
  intro w g
  obtain ⟨w', hr⟩ := exec_cmpEq hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem runs_inpEmpty {PC : Type} {code : PC → Instr PC} {p emp nonemp : PC}
    (hc : code p = .inpEmpty emp nonemp) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code 1 p R i a o (if i.isEmpty then emp else nonemp) R i a o := by
  intro w g
  obtain ⟨w', hr⟩ := exec_inpEmpty hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem runs_emitPair {PC : Type} {code : PC → Instr PC} {p next : PC}
    {scale offX offY : ℕ} (hc : code p = .emitPair scale offX offY next)
    (R : Reg → ℕ) (i a o : List Bool) :
    let vx := scale * R .rX + offX
    let vy := scale * R .rY + offY
    Runs code (720 * (vx + vy) + R .rX + R .rY + 700) p R i a o
      next (update (update R .rX 0) .rY 0) i ((delimit (bitEncode (vx, vy))).reverse ++ a) o := by
  intro vx vy w g
  obtain ⟨w', hr⟩ := exec_emitPair hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem runs_flushList {PC : Type} {code : PC → Instr PC} {p next : PC}
    (hc : code p = .flushList next) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code (4 * a.length + 4) p R i a o next R i [] (delimit a.reverse ++ o) := by
  intro w g
  obtain ⟨w', hr⟩ := exec_flushList hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem runs_emitGenes {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .emitGenes r next) (R : Reg → ℕ) (i o : List Bool) :
    Runs code (10 * R r + 4) p R i [] o next (update R r 0) i []
      (delimit (bitEncode (List.replicate (R r) true)) ++ o) := by
  intro w g
  obtain ⟨w', hr⟩ := exec_emitGenes hc ⟨R, i, [], o, g⟩ rfl w
  exact ⟨w', g, hr⟩

theorem runs_emitK {PC : Type} {code : PC → Instr PC} {p next : PC} {r : Reg}
    (hc : code p = .emitK r next) (R : Reg → ℕ) (i a o : List Bool) :
    Runs code (715 * R r + 320) p R i a o next (update R r 0) i a (bitEncode (R r) ++ o) := by
  intro w g
  obtain ⟨w', hr⟩ := exec_emitK hc ⟨R, i, a, o, g⟩ w
  exact ⟨w', g, hr⟩

theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten =
    ((xs.map bitEncode).map delimit).flatten ++ ((ys.map bitEncode).map delimit).flatten
  simp [List.map_append, List.flatten_append]

theorem bitEncode_list_len_le (xs : List (ℕ × ℕ)) (B : ℕ)
    (hB : ∀ p ∈ xs, p.1 ≤ B ∧ p.2 ≤ B) :
    (bitEncode xs).length ≤ xs.length * (6 * B + 12) := by
  induction xs with
  | nil => simp [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  | cons p xs ih =>
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, List.length_append, length_delimit]
    have hp := hB p (by simp)
    have h1 : (bitEncode p).length ≤ 3 * B + 5 := by
      change (delimit (Computability.encodeNat p.1) ++ Computability.encodeNat p.2).length ≤ _
      have ha := EmitSS.encodeNat_length_le p.1
      have hb := EmitSS.encodeNat_length_le p.2
      simp only [List.length_append, length_delimit]
      omega
    have h2 := ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons]
    nlinarith

-- ### Concrete DCJ median reduction program `dcjCode`

def g3Pairs : List ((Fin 3 × Fin 4 × Fin 6) × (Fin 3 × Fin 4 × Fin 6)) :=
  g3Arcs ++ g3Loops.map fun p => (p, p)

theorem g3Pairs_length : g3Pairs.length = 45 := by decide

theorem internalEdges_length : internalEdges.length = 24 := by decide

def g3VertOff (p : Fin 3 × Fin 4 × Fin 6) : ℕ :=
  if p.2.1.val < 3 then
    if p.1.val = 0 then 0 else if p.1.val = 1 then 6 else 7
  else p.1.val

def g2PairSpec : Fin 6 → Bool × ℕ × Bool × ℕ
  | ⟨0, _⟩ => (false, 3, true, 4)
  | ⟨1, _⟩ => (true, 4, false, 10)
  | ⟨2, _⟩ => (false, 10, true, 3)
  | ⟨3, _⟩ => (true, 3, false, 4)
  | ⟨4, _⟩ => (false, 4, true, 10)
  | ⟨5, _⟩ => (true, 10, false, 3)

def g2LoopOff : Fin 3 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 10

def isG3Kind (k : Fin 9) (a : Fin 6) : Bool :=
  (a.val == 0 && (k.val == 3 || k.val == 4)) || (a.val == 1 && k.val == 4)

def isG2Kind (k : Fin 9) (a : Fin 6) : Bool :=
  k.val < 3 && ((a.val == 3 && k.val == 0) || (a.val == 4 && (k.val == 0 || k.val == 1)))

inductive PC
  | p0_rdN | p0_cntE | p0_Q1 | p0_Q2 | p0_Q6 | p0_Q18
  | p0_CB_init | p0_CB_dec | p0_CB_add
  | p0_V1 | p0_V2
  | p0_K1 | p0_K2 | p0_K3 | p0_K4 | p0_K5
  | p1_emitK
  | p2a_init | p2a_dec | p2a_x (k : Fin 24) | p2a_y (k : Fin 24) | p2a_emit (k : Fin 24)
  | p2a_inc | p2a_clr
  | p2b_init | p2b_vcDec | p2b_vcB1 | p2b_eInit | p2b_eDec
  | p2b_e0x (k : Fin 9) (a : Fin 6) | p2b_e0y (k : Fin 9) (a : Fin 6)
  | p2b_e0 (k : Fin 9) (a : Fin 6)
  | p2b_e1x (k : Fin 9) (a : Fin 6) | p2b_e1y (k : Fin 9) (a : Fin 6)
  | p2b_e1 (k : Fin 9) (a : Fin 6)
  | p2b_e2x (k : Fin 9) (a : Fin 6) | p2b_e2z (k : Fin 9) (a : Fin 6)
  | p2b_e2y0a (k : Fin 9) (a : Fin 6) | p2b_e2y0b (k : Fin 9) (a : Fin 6)
  | p2b_e2y0c (k : Fin 9) (a : Fin 6)
  | p2b_e2y1a (k : Fin 9) (a : Fin 6) | p2b_e2y1b (k : Fin 9) (a : Fin 6)
  | p2b_e2 (k : Fin 9) (a : Fin 6)
  | p2b_l4x (k : Fin 9) (a : Fin 6) | p2b_l4y (k : Fin 9) (a : Fin 6)
  | p2b_l4 (k : Fin 9) (a : Fin 6)
  | p2b_l5x (k : Fin 9) (a : Fin 6) | p2b_l5y (k : Fin 9) (a : Fin 6)
  | p2b_l5 (k : Fin 9) (a : Fin 6)
  | p2b_l3x (k : Fin 9) (a : Fin 6) | p2b_l3y (k : Fin 9) (a : Fin 6)
  | p2b_l3 (k : Fin 9) (a : Fin 6)
  | p2b_bInc1 (k : Fin 9) | p2b_bInc2 (k : Fin 9)
  | p2b_vcClrU | p2b_vcClrB1 | p2b_vcInc | p2b_clrC3
  | p2c_init1 | p2c_init2 | p2c_dec
  | p2c_x1 (k : Fin 45) | p2c_x2 (k : Fin 45) | p2c_x3 (k : Fin 45)
  | p2c_y1 (k : Fin 45) | p2c_y2 (k : Fin 45) | p2c_y3 (k : Fin 45)
  | p2c_emit (k : Fin 45)
  | p2c_inc1 | p2c_inc2 | p2c_clr1 | p2c_clr2
  | p2d_loop | p2d_rdU | p2d_rdV
  | p2d_b1Init | p2d_b1J | p2d_b1Dec | p2d_b1Add
  | p2d_b2Init | p2d_b2J | p2d_b2Dec | p2d_b2Add
  | p2d_p1 (c : Fin 3) (m : Fin 6) | p2d_p2 (c : Fin 3) (m : Fin 6)
  | p2d_p3 (c : Fin 3) (m : Fin 6) | p2d_p4 (c : Fin 3) (m : Fin 6)
  | p2d_pEmit (c : Fin 3) (m : Fin 6)
  | p2d_wClrB1 | p2d_wClrB2 | p2d_wInitN | p2d_wInitB1 | p2d_wDec
  | p2d_wCmpU | p2d_wCmpV
  | p2d_wl1 (c : Fin 3) (m : Fin 3) | p2d_wl2 (c : Fin 3) (m : Fin 3)
  | p2d_wl3 (c : Fin 3) (m : Fin 3) | p2d_wl4 (c : Fin 3) (m : Fin 3)
  | p2d_wlEmit (c : Fin 3) (m : Fin 3)
  | p2d_wNext1 | p2d_wNext2
  | p2d_eClr1 | p2d_eClr2 | p2d_eClr3 | p2d_eClr4 | p2d_eIncJ
  | p2d_clrJ | p2_flush
  | p3_init | p3_dec | p3_x1 | p3_y1 | p3_e1 | p3_x2 | p3_y2 | p3_e2 | p3_inc | p3_clr | p3_flush
  | p4_init | p4_dec | p4_x | p4_y | p4_e | p4_inc | p4_clr | p4_flush
  | p5_init | p5_genes | p5_finish | done
  deriving DecidableEq

def pcScalar : List PC :=
  [.p0_rdN, .p0_cntE, .p0_Q1, .p0_Q2, .p0_Q6, .p0_Q18, .p0_CB_init, .p0_CB_dec, .p0_CB_add,
   .p0_V1, .p0_V2, .p0_K1, .p0_K2, .p0_K3, .p0_K4, .p0_K5, .p1_emitK,
   .p2a_init, .p2a_dec, .p2a_inc, .p2a_clr,
   .p2b_init, .p2b_vcDec, .p2b_vcB1, .p2b_eInit, .p2b_eDec,
   .p2b_vcClrU, .p2b_vcClrB1, .p2b_vcInc, .p2b_clrC3,
   .p2c_init1, .p2c_init2, .p2c_dec, .p2c_inc1, .p2c_inc2, .p2c_clr1, .p2c_clr2,
   .p2d_loop, .p2d_rdU, .p2d_rdV, .p2d_b1Init, .p2d_b1J, .p2d_b1Dec, .p2d_b1Add,
   .p2d_b2Init, .p2d_b2J, .p2d_b2Dec, .p2d_b2Add,
   .p2d_wClrB1, .p2d_wClrB2, .p2d_wInitN, .p2d_wInitB1, .p2d_wDec, .p2d_wCmpU, .p2d_wCmpV,
   .p2d_wNext1, .p2d_wNext2, .p2d_eClr1, .p2d_eClr2, .p2d_eClr3, .p2d_eClr4, .p2d_eIncJ,
   .p2d_clrJ, .p2_flush,
   .p3_init, .p3_dec, .p3_x1, .p3_y1, .p3_e1, .p3_x2, .p3_y2, .p3_e2, .p3_inc, .p3_clr, .p3_flush,
   .p4_init, .p4_dec, .p4_x, .p4_y, .p4_e, .p4_inc, .p4_clr, .p4_flush,
   .p5_init, .p5_genes, .p5_finish, .done]

def pcParam : List PC :=
  (List.finRange 24).map .p2a_x ++ (List.finRange 24).map .p2a_y ++
  (List.finRange 24).map .p2a_emit ++
  (List.finRange 9).map .p2b_bInc1 ++ (List.finRange 9).map .p2b_bInc2 ++
  ((List.finRange 9).flatMap fun k =>
    (List.finRange 6).flatMap fun a =>
      [.p2b_e0x k a, .p2b_e0y k a, .p2b_e0 k a, .p2b_e1x k a, .p2b_e1y k a, .p2b_e1 k a,
       .p2b_e2x k a, .p2b_e2z k a, .p2b_e2y0a k a, .p2b_e2y0b k a, .p2b_e2y0c k a,
       .p2b_e2y1a k a, .p2b_e2y1b k a, .p2b_e2 k a,
       .p2b_l4x k a, .p2b_l4y k a, .p2b_l4 k a, .p2b_l5x k a, .p2b_l5y k a, .p2b_l5 k a,
       .p2b_l3x k a, .p2b_l3y k a, .p2b_l3 k a]) ++
  (List.finRange 45).map .p2c_x1 ++ (List.finRange 45).map .p2c_x2 ++
  (List.finRange 45).map .p2c_x3 ++ (List.finRange 45).map .p2c_y1 ++
  (List.finRange 45).map .p2c_y2 ++ (List.finRange 45).map .p2c_y3 ++
  (List.finRange 45).map .p2c_emit ++
  ((List.finRange 3).flatMap fun c =>
    (List.finRange 6).flatMap fun m =>
      [.p2d_p1 c m, .p2d_p2 c m, .p2d_p3 c m, .p2d_p4 c m, .p2d_pEmit c m]) ++
  ((List.finRange 3).flatMap fun c =>
    (List.finRange 3).flatMap fun m =>
      [.p2d_wl1 c m, .p2d_wl2 c m, .p2d_wl3 c m, .p2d_wl4 c m, .p2d_wlEmit c m])

noncomputable instance : Fintype PC := Fintype.ofList (pcScalar ++ pcParam) (by
  intro p
  rw [List.mem_append]
  cases p
  all_goals
    first
    | exact Or.inl (by decide)
    | exact Or.inr (by simp [pcParam]))

def p2bNextA (k : Fin 9) (a : Fin 6) : PC :=
  if h : a.val + 1 < 6 then .p2b_e0x k ⟨a.val + 1, h⟩ else .p2b_bInc1 k

def p2bNextB (k : Fin 9) : PC :=
  if h1 : k.val < 2 then .p2b_e0x ⟨k.val + 1, by omega⟩ 0
  else if k.val = 2 then .p2b_eDec
  else if h2 : k.val < 8 then .p2b_e0x ⟨k.val + 1, by omega⟩ 0
  else .p2b_vcClrU

def p2dNextP (c : Fin 3) (m : Fin 6) : PC :=
  if hm : m.val + 1 < 6 then .p2d_p1 c ⟨m.val + 1, hm⟩
  else if hc : c.val + 1 < 3 then .p2d_p1 ⟨c.val + 1, hc⟩ 0
  else .p2d_wClrB1

def p2dNextWL (c : Fin 3) (m : Fin 3) : PC :=
  if hm : m.val + 1 < 3 then .p2d_wl1 c ⟨m.val + 1, hm⟩
  else if hc : c.val + 1 < 3 then .p2d_wl1 ⟨c.val + 1, hc⟩ 0
  else .p2d_wNext1

def dcjCode : PC → Instr PC
  | .p0_rdN => .rdUnary .rN .p0_cntE .done
  | .p0_cntE => .copyInpCount .rE .p0_Q1 .done
  | .p0_Q1 => .addMul .rQ .rE 3 (by decide) .p0_Q2
  | .p0_Q2 => .addConst .rQ 6 .p0_Q6
  | .p0_Q6 => .addMul .rQ6 .rQ 6 (by decide) .p0_Q18
  | .p0_Q18 => .addMul .rQ18 .rQ 18 (by decide) .p0_CB_init
  | .p0_CB_init => .addMul .rC1 .rN 1 (by decide) .p0_CB_dec
  | .p0_CB_dec => .dec .rC1 .p0_CB_add .p0_V1
  | .p0_CB_add => .addMul .rCB .rQ18 1 (by decide) .p0_CB_dec
  | .p0_V1 => .addMul .rV .rCB 1 (by decide) .p0_V2
  | .p0_V2 => .addMul .rV .rN 3 (by decide) .p0_K1
  | .p0_K1 => .addMul .rK .rCB 41 (by decide) .p0_K2
  | .p0_K2 => .addMul .rK .rN 50 (by decide) .p0_K3
  | .p0_K3 => .addMul .rK .rN 50 (by decide) .p0_K4
  | .p0_K4 => .addMul .rK .rN 39 (by decide) .p0_K5
  | .p0_K5 => .addMul .rK .rE 12 (by decide) .p1_emitK
  | .p1_emitK => .emitK .rK .p2a_init
  | .p2a_init => .addMul .rC1 .rV 1 (by decide) .p2a_dec
  | .p2a_dec => .dec .rC1 (.p2a_x 0) .p2a_clr
  | .p2a_x k => .addMul .rX .rC3 1 (by decide) (.p2a_y k)
  | .p2a_y k => .addMul .rY .rC3 1 (by decide) (.p2a_emit k)
  | .p2a_emit k =>
      let e := internalEdges[k.val]'(by rw [internalEdges_length]; exact k.isLt)
      let nxt := if h : k.val + 1 < 24 then .p2a_x ⟨k.val + 1, h⟩ else .p2a_inc
      .emitPair 60 e.1.val e.2.val nxt
  | .p2a_inc => .addConst .rC3 1 .p2a_dec
  | .p2a_clr => .clear .rC3 .p2b_init
  | .p2b_init => .addMul .rC1 .rN 3 (by decide) .p2b_vcDec
  | .p2b_vcDec => .dec .rC1 .p2b_vcB1 .p2b_clrC3
  | .p2b_vcB1 => .addMul .rB1 .rC3 1 (by decide) .p2b_eInit
  | .p2b_eInit => .addMul .rC2 .rE 1 (by decide) .p2b_eDec
  | .p2b_eDec => .dec .rC2 (.p2b_e0x 0 0) (.p2b_e0x 3 0)
  | .p2b_e0x k a => .addMul .rX .rB1 1 (by decide) (.p2b_e0y k a)
  | .p2b_e0y k a => .addMul .rY .rB1 1 (by decide) (.p2b_e0 k a)
  | .p2b_e0 k a =>
      .emitPair 60 (60 * a.val + (outPort 0).val) (60 * ((a.val + 1) % 6) + (inPort 0).val)
        (.p2b_e1x k a)
  | .p2b_e1x k a => .addMul .rX .rB1 1 (by decide) (.p2b_e1y k a)
  | .p2b_e1y k a =>
      if k.val = 8 then .addMul .rY .rC3 1 (by decide) (.p2b_e1 k a)
      else .addMul .rY .rB1 1 (by decide) (.p2b_e1 k a)
  | .p2b_e1 k a =>
      let dy := if k.val = 8 then 0 else 6
      .emitPair 60 (60 * a.val + (outPort 1).val) (60 * (dy + a.val) + (inPort 1).val)
        (.p2b_e2x k a)
  | .p2b_e2x k a => .addMul .rX .rB1 1 (by decide) (.p2b_e2z k a)
  | .p2b_e2z k a => .isZero .rU (.p2b_e2y0a k a) (.p2b_e2y1a k a)
  | .p2b_e2y0a k a => .addMul .rY .rC3 1 (by decide) (.p2b_e2y0b k a)
  | .p2b_e2y0b k a => .addMul .rY .rQ6 1 (by decide) (.p2b_e2y0c k a)
  | .p2b_e2y0c k a => .subConst .rY 6 (.p2b_e2 k a)
  | .p2b_e2y1a k a => .addMul .rY .rB1 1 (by decide) (.p2b_e2y1b k a)
  | .p2b_e2y1b k a => .subConst .rY 6 (.p2b_e2 k a)
  | .p2b_e2 k a =>
      let nxt := if isG3Kind k a then p2bNextA k a else .p2b_l4x k a
      .emitPair 60 (60 * a.val + (outPort 2).val) (60 * ((a.val + 5) % 6) + (inPort 2).val) nxt
  | .p2b_l4x k a => .addMul .rX .rB1 1 (by decide) (.p2b_l4y k a)
  | .p2b_l4y k a => .addMul .rY .rB1 1 (by decide) (.p2b_l4 k a)
  | .p2b_l4 k a =>
      .emitPair 60 (60 * a.val + (outPort 4).val) (60 * a.val + (inPort 4).val) (.p2b_l5x k a)
  | .p2b_l5x k a => .addMul .rX .rB1 1 (by decide) (.p2b_l5y k a)
  | .p2b_l5y k a => .addMul .rY .rB1 1 (by decide) (.p2b_l5 k a)
  | .p2b_l5 k a =>
      let nxt := if isG2Kind k a then p2bNextA k a else .p2b_l3x k a
      .emitPair 60 (60 * a.val + (outPort 5).val) (60 * a.val + (inPort 5).val) nxt
  | .p2b_l3x k a => .addMul .rX .rB1 1 (by decide) (.p2b_l3y k a)
  | .p2b_l3y k a => .addMul .rY .rB1 1 (by decide) (.p2b_l3 k a)
  | .p2b_l3 k a =>
      .emitPair 60 (60 * a.val + (outPort 3).val) (60 * a.val + (inPort 3).val) (p2bNextA k a)
  | .p2b_bInc1 k => .addConst .rU 6 (.p2b_bInc2 k)
  | .p2b_bInc2 k => .addConst .rB1 6 (p2bNextB k)
  | .p2b_vcClrU => .clear .rU .p2b_vcClrB1
  | .p2b_vcClrB1 => .clear .rB1 .p2b_vcInc
  | .p2b_vcInc => .addMul .rC3 .rQ6 1 (by decide) .p2b_vcDec
  | .p2b_clrC3 => .clear .rC3 .p2c_init1
  | .p2c_init1 => .addMul .rC1 .rN 1 (by decide) .p2c_init2
  | .p2c_init2 => .addMul .rU .rCB 1 (by decide) .p2c_dec
  | .p2c_dec => .dec .rC1 (.p2c_x1 0) .p2c_clr1
  | .p2c_x1 k =>
      let p1 := (g3Pairs[k.val]'(by rw [g3Pairs_length]; exact k.isLt)).1
      if p1.2.1.val < 3 then .addMul .rX .rC3 1 (by decide) (.p2c_x2 k)
      else .addMul .rX .rU 1 (by decide) (.p2c_y1 k)
  | .p2c_x2 k =>
      let p1 := (g3Pairs[k.val]'(by rw [g3Pairs_length]; exact k.isLt)).1
      .addMul .rX .rQ6 p1.2.1.val (by decide) (.p2c_x3 k)
  | .p2c_x3 k => .addMul .rX .rE 18 (by decide) (.p2c_y1 k)
  | .p2c_y1 k =>
      let p2 := (g3Pairs[k.val]'(by rw [g3Pairs_length]; exact k.isLt)).2
      if p2.2.1.val < 3 then .addMul .rY .rC3 1 (by decide) (.p2c_y2 k)
      else .addMul .rY .rU 1 (by decide) (.p2c_emit k)
  | .p2c_y2 k =>
      let p2 := (g3Pairs[k.val]'(by rw [g3Pairs_length]; exact k.isLt)).2
      .addMul .rY .rQ6 p2.2.1.val (by decide) (.p2c_y3 k)
  | .p2c_y3 k => .addMul .rY .rE 18 (by decide) (.p2c_emit k)
  | .p2c_emit k =>
      let pr := g3Pairs[k.val]'(by rw [g3Pairs_length]; exact k.isLt)
      let nxt := if h : k.val + 1 < 45 then .p2c_x1 ⟨k.val + 1, h⟩ else .p2c_inc1
      .emitPair 60 (60 * g3VertOff pr.1 + (outPort pr.1.2.2).val)
        (60 * g3VertOff pr.2 + (inPort pr.2.2.2).val) nxt
  | .p2c_inc1 => .addMul .rC3 .rQ18 1 (by decide) .p2c_inc2
  | .p2c_inc2 => .addConst .rU 3 .p2c_dec
  | .p2c_clr1 => .clear .rC3 .p2c_clr2
  | .p2c_clr2 => .clear .rU .p2d_loop
  | .p2d_loop => .inpEmpty .p2d_clrJ .p2d_rdU
  | .p2d_rdU => .rdUnary .rU .p2d_rdV .done
  | .p2d_rdV => .rdUnary .rW .p2d_b1Init .done
  | .p2d_b1Init => .addMul .rC2 .rU 1 (by decide) .p2d_b1J
  | .p2d_b1J => .addMul .rB1 .rJ 1 (by decide) .p2d_b1Dec
  | .p2d_b1Dec => .dec .rC2 .p2d_b1Add .p2d_b2Init
  | .p2d_b1Add => .addMul .rB1 .rQ18 1 (by decide) .p2d_b1Dec
  | .p2d_b2Init => .addMul .rC2 .rW 1 (by decide) .p2d_b2J
  | .p2d_b2J => .addMul .rB2 .rJ 1 (by decide) .p2d_b2Dec
  | .p2d_b2Dec => .dec .rC2 .p2d_b2Add (.p2d_p1 0 0)
  | .p2d_b2Add => .addMul .rB2 .rQ18 1 (by decide) .p2d_b2Dec
  | .p2d_p1 c m =>
      let sp := g2PairSpec m
      if sp.1 then .addMul .rX .rB2 1 (by decide) (.p2d_p2 c m)
      else .addMul .rX .rB1 1 (by decide) (.p2d_p2 c m)
  | .p2d_p2 c m => .addMul .rX .rQ6 c.val (by decide) (.p2d_p3 c m)
  | .p2d_p3 c m =>
      let sp := g2PairSpec m
      if sp.2.2.1 then .addMul .rY .rB2 1 (by decide) (.p2d_p4 c m)
      else .addMul .rY .rB1 1 (by decide) (.p2d_p4 c m)
  | .p2d_p4 c m => .addMul .rY .rQ6 c.val (by decide) (.p2d_pEmit c m)
  | .p2d_pEmit c m =>
      let sp := g2PairSpec m
      .emitPair 60 (60 * sp.2.1 + (outPort 3).val) (60 * sp.2.2.2 + (inPort 3).val)
        (p2dNextP c m)
  | .p2d_wClrB1 => .clear .rB1 .p2d_wClrB2
  | .p2d_wClrB2 => .clear .rB2 .p2d_wInitN
  | .p2d_wInitN => .addMul .rC1 .rN 1 (by decide) .p2d_wInitB1
  | .p2d_wInitB1 => .addMul .rB1 .rJ 1 (by decide) .p2d_wDec
  | .p2d_wDec => .dec .rC1 .p2d_wCmpU .p2d_eClr1
  | .p2d_wCmpU => .cmpEq .rC2 .rU (by decide) .p2d_wNext1 .p2d_wCmpV
  | .p2d_wCmpV => .cmpEq .rC2 .rW (by decide) .p2d_wNext1 (.p2d_wl1 0 0)
  | .p2d_wl1 c m => .addMul .rX .rB1 1 (by decide) (.p2d_wl2 c m)
  | .p2d_wl2 c m => .addMul .rX .rQ6 c.val (by decide) (.p2d_wl3 c m)
  | .p2d_wl3 c m => .addMul .rY .rB1 1 (by decide) (.p2d_wl4 c m)
  | .p2d_wl4 c m => .addMul .rY .rQ6 c.val (by decide) (.p2d_wlEmit c m)
  | .p2d_wlEmit c m =>
      let off := g2LoopOff m
      .emitPair 60 (60 * off + (outPort 3).val) (60 * off + (inPort 3).val) (p2dNextWL c m)
  | .p2d_wNext1 => .addConst .rC2 1 .p2d_wNext2
  | .p2d_wNext2 => .addMul .rB1 .rQ18 1 (by decide) .p2d_wDec
  | .p2d_eClr1 => .clear .rU .p2d_eClr2
  | .p2d_eClr2 => .clear .rW .p2d_eClr3
  | .p2d_eClr3 => .clear .rB1 .p2d_eClr4
  | .p2d_eClr4 => .clear .rC2 .p2d_eIncJ
  | .p2d_eIncJ => .addConst .rJ 18 .p2d_loop
  | .p2d_clrJ => .clear .rJ .p2_flush
  | .p2_flush => .flushList .p3_init
  | .p3_init => .addMul .rC1 .rV 15 (by decide) .p3_dec
  | .p3_dec => .dec .rC1 .p3_x1 .p3_clr
  | .p3_x1 => .addMul .rX .rC3 1 (by decide) .p3_y1
  | .p3_y1 => .addMul .rY .rC3 1 (by decide) .p3_e1
  | .p3_e1 => .emitPair 4 0 3 .p3_x2
  | .p3_x2 => .addMul .rX .rC3 1 (by decide) .p3_y2
  | .p3_y2 => .addMul .rY .rC3 1 (by decide) .p3_e2
  | .p3_e2 => .emitPair 4 1 2 .p3_inc
  | .p3_inc => .addConst .rC3 1 .p3_dec
  | .p3_clr => .clear .rC3 .p3_flush
  | .p3_flush => .flushList .p4_init
  | .p4_init => .addMul .rC1 .rV 30 (by decide) .p4_dec
  | .p4_dec => .dec .rC1 .p4_x .p4_clr
  | .p4_x => .addMul .rX .rC3 1 (by decide) .p4_y
  | .p4_y => .addMul .rY .rC3 1 (by decide) .p4_e
  | .p4_e => .emitPair 2 0 1 .p4_inc
  | .p4_inc => .addConst .rC3 1 .p4_dec
  | .p4_clr => .clear .rC3 .p4_flush
  | .p4_flush => .flushList .p5_init
  | .p5_init => .addMul .rC1 .rV 30 (by decide) .p5_genes
  | .p5_genes => .emitGenes .rC1 .p5_finish
  | .p5_finish => .finishOut .done
  | .done => .halt

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Emit
