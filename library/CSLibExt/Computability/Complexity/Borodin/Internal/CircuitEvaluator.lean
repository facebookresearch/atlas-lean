/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Borodin.Internal.FlatCircuitGates
public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Simulation

/-!
# Evaluating a uniform circuit in small space

One machine that evaluates every circuit described by two given machines, one that computes the
number of gates from `1^n` and one that computes the description of gate `j` from `(1^n, j)`, in
space linear in the depth of the circuit, in the length of gate indices and in the space of the two
machines (`exists_evaluator`). Its program keeps the directions taken from the output gate to the
current gate, one bit for each level, and computes the index of the current gate from them.
-/

set_option autoImplicit false

namespace Cslib.Complexity.CircuitEvaluator

open _root_.Turing MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Classes Cslib.Complexity.FlatCircuitGates
open Cslib.Turing.MultiTapeTM.StackProgram

/-! ### Stacks and registers -/

/- The stacks of the evaluator: the index of the output gate, the index of the queried gate cut
at the virtual input head, the captured output of a machine, the description being read, the kind
and the two references of the gate, the path from the output gate and its reversal, a scratch
stack, and the work tapes of the two machines. -/
private inductive EvK (k₁ k₂ : ℕ) where
  /- the index of the output gate -/
  | root
  /- the index of the queried gate, left of the virtual input head -/
  | jl
  /- the index of the queried gate, from the virtual input head on -/
  | jr
  /- the captured output of a machine -/
  | cap
  /- the description of the queried gate -/
  | d
  /- the kind of the queried gate, or a counter -/
  | a
  /- the first reference -/
  | b
  /- the second reference -/
  | c
  /- the path from the output gate, its last direction on top -/
  | P
  /- the part of the path still to follow -/
  | Q
  /- a scratch stack -/
  | tmp
  /- the work tapes of the machine giving the number of gates -/
  | w1 (key : SimKey k₁)
  /- the work tapes of the machine giving the gates -/
  | w2 (key : SimKey k₂)
  deriving DecidableEq, Fintype

/- The control part of the register of the evaluator. -/
@[ext]
private structure EvCtl where
  /- the residue of the virtual input head in a group of six letters, `1` in the index -/
  e : Fin 6
  /- the virtual input head is on the left boundary -/
  left : Bool
  /- the input head has just moved left -/
  chk : Bool
  /- the last letter of the kind of the gate -/
  k0 : Option Bool
  /- the letter before `k0` -/
  k1 : Option Bool
  /- the letter before `k1` -/
  k2 : Option Bool
  /- the gate has a first reference -/
  has0 : Bool
  /- the gate has a second reference -/
  has1 : Bool
  /- `none` when a gate is to be evaluated, its value when it has been -/
  mode : Option Bool
  /- the direction being followed -/
  dir : Bool
  /- the direction of the evaluated gate from its parent -/
  ud : Bool

private instance EvCtl.finite : Finite EvCtl :=
  Finite.of_injective (fun c : EvCtl => (c.e, c.left, c.chk, c.k0, c.k1, c.k2, c.has0, c.has1,
    c.mode, c.dir, c.ud)) fun c c' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
      exact EvCtl.ext h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

/- The control part between two steps of the evaluation. -/
private def ctl (mode : Option Bool) : EvCtl :=
  ⟨0, false, false, none, none, none, false, false, mode, false, false⟩

/- The register of the evaluator. -/
private abbrev EvReg (k₁ k₂ : ℕ) (Q₁ Q₂ : Type) := SimReg k₁ Q₁ × SimReg k₂ Q₂ × EvCtl

/- The contents of the stacks between two runs of a machine. -/
private structure EvS where
  /- see `EvK.root` -/
  root : List Bool := []
  /- see `EvK.jl` -/
  jl : List Bool := []
  /- see `EvK.jr` -/
  jr : List Bool := []
  /- see `EvK.cap` -/
  cap : List Bool := []
  /- see `EvK.d` -/
  d : List Bool := []
  /- see `EvK.a` -/
  a : List Bool := []
  /- see `EvK.b` -/
  b : List Bool := []
  /- see `EvK.c` -/
  c : List Bool := []
  /- see `EvK.P` -/
  P : List Bool := []
  /- see `EvK.Q` -/
  Q : List Bool := []
  /- see `EvK.tmp` -/
  tmp : List Bool := []

variable {k₁ k₂ : ℕ} {Q₁ Q₂ : Type} {x : List Bool} {B : ℕ}

/- The stacks with given contents and empty work tapes. -/
private def EvS.stk (s : EvS) : EvK k₁ k₂ → List Bool
  | .root => s.root
  | .jl => s.jl
  | .jr => s.jr
  | .cap => s.cap
  | .d => s.d
  | .a => s.a
  | .b => s.b
  | .c => s.c
  | .P => s.P
  | .Q => s.Q
  | .tmp => s.tmp
  | .w1 _ => []
  | .w2 _ => []

/- All contents have length at most `B`. -/
private structure EvS.Fits (s : EvS) (B : ℕ) : Prop where
  root : s.root.length ≤ B
  jl : s.jl.length ≤ B
  jr : s.jr.length ≤ B
  cap : s.cap.length ≤ B
  d : s.d.length ≤ B
  a : s.a.length ≤ B
  b : s.b.length ≤ B
  c : s.c.length ≤ B
  P : s.P.length ≤ B
  Q : s.Q.length ≤ B
  tmp : s.tmp.length ≤ B

/-- The part of a register that holds a simulated machine with `k` work tapes and the states `Q`
when no machine runs: no state, and no pending moves of the heads. -/
@[expose] public def idle (k : ℕ) (Q : Type) : SimReg k Q := (none, fun _ => 0, 0)

/- The store with given control, contents, input head and no output. -/
private def st (r : EvCtl) (s : EvS) (p : Fin (x.length + 2)) :
    Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x :=
  ⟨(idle k₁ Q₁, idle k₂ Q₂, r), s.stk, p, []⟩

private lemma st_fits {r : EvCtl} {s : EvS} {p : Fin (x.length + 2)} :
    (st r s p : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B ↔ s.Fits B := by
  constructor
  · intro h
    exact ⟨h .root, h .jl, h .jr, h .cap, h .d, h .a, h .b, h .c, h .P, h .Q, h .tmp⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ k
    cases k <;> first | assumption | simp [st, EvS.stk]

section Set

variable (r : EvCtl) (s : EvS) (p : Fin (x.length + 2)) (l : List Bool)

local notation "S₀" => (st r s p : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)

@[simp] private lemma set_root : (S₀).set .root l = st r { s with root := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_jl : (S₀).set .jl l = st r { s with jl := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_jr : (S₀).set .jr l = st r { s with jr := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_cap : (S₀).set .cap l = st r { s with cap := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_d : (S₀).set .d l = st r { s with d := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_a : (S₀).set .a l = st r { s with a := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_b : (S₀).set .b l = st r { s with b := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_c : (S₀).set .c l = st r { s with c := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_P : (S₀).set .P l = st r { s with P := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_Q : (S₀).set .Q l = st r { s with Q := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma set_tmp : (S₀).set .tmp l = st r { s with tmp := l } p :=
  Store.ext rfl (funext fun k => by cases k <;> simp [st, EvS.stk]) rfl rfl
@[simp] private lemma st_root : (S₀).stk .root = s.root := rfl
@[simp] private lemma st_jl : (S₀).stk .jl = s.jl := rfl
@[simp] private lemma st_jr : (S₀).stk .jr = s.jr := rfl
@[simp] private lemma st_cap : (S₀).stk .cap = s.cap := rfl
@[simp] private lemma st_d : (S₀).stk .d = s.d := rfl
@[simp] private lemma st_a : (S₀).stk .a = s.a := rfl
@[simp] private lemma st_b : (S₀).stk .b = s.b := rfl
@[simp] private lemma st_c : (S₀).stk .c = s.c := rfl
@[simp] private lemma st_P : (S₀).stk .P = s.P := rfl
@[simp] private lemma st_Q : (S₀).stk .Q = s.Q := rfl
@[simp] private lemma st_tmp : (S₀).stk .tmp = s.tmp := rfl
@[simp] private lemma st_pos : (S₀).pos = p := rfl
@[simp] private lemma st_reg : (S₀).reg = (idle k₁ Q₁, idle k₂ Q₂, r) := rfl
@[simp] private lemma st_setPos (q : Fin (x.length + 2)) : (S₀).setPos q = st r s q := rfl
@[simp] private lemma st_setReg (r' : EvCtl) :
    (S₀).setReg (idle k₁ Q₁, idle k₂ Q₂, r') = st r' s p := rfl

end Set

/-! ### The word given to the machine describing the gates -/

/-- **The input word of a machine that describes the gates of a circuit.** For a circuit with `n`
inputs and a word `J`, usually the binary form of the index of a gate: `n` groups of the six letters
`true, true, true, true, true, false`, the separator `false`, and `J`. -/
@[expose] public def pword (n : ℕ) (J : List Bool) : List Bool :=
  (List.replicate n [true, true, true, true, true, false]).flatten ++ false :: J

/-- The word `pword (n + 1) J` consists of the six letters `true, true, true, true, true, false` and
the word `pword n J`. -/
public lemma pword_succ (n : ℕ) (J : List Bool) :
    pword (n + 1) J = true :: true :: true :: true :: true :: false :: pword n J := by
  simp [pword, List.replicate_succ]

/-- The encoding of the pair `(1^n, j)` of the word of `n` letters `true` and a number `j` as a
bitstring is `pword n J`, where `J` is the binary form of `j`. -/
public lemma bitEncode_eq_pword (n j : ℕ) :
    bitEncode ((List.replicate n true, j) : List Bool × ℕ) =
      pword n (Computability.encodeNat j) := by
  change delimit (((List.replicate n true).map bitEncode).map delimit).flatten ++
    Computability.encodeNat j = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pword_succ, ← ih]
    rfl

/-- The word `pword n J` has length `6 * n + 1 + |J|`, where `|J|` is the length of `J`. -/
public lemma length_pword (n : ℕ) (J : List Bool) : (pword n J).length = 6 * n + 1 + J.length := by
  induction n with
  | zero => simp [pword]; omega
  | succ n ih => rw [pword_succ]; simp only [List.length_cons, ih]; omega

/-- The letter of `pword n J` with index `i < 6 * n`, counted from `0`, is `false` if `i` has the
remainder `5` on division by `6`, and `true` otherwise. -/
public lemma getElem?_pword_group (n : ℕ) (J : List Bool) {i : ℕ} (hi : i < 6 * n) :
    (pword n J)[i]? = some (decide (i % 6 ≠ 5)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pword_succ]
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | i + 6 =>
      simp only [List.getElem?_cons_succ]
      rw [ih (by omega)]
      simp

/-- From the index `6 * n` on, counted from `0`, the letters of `pword n J` are those of the word
that consists of the separator `false` and `J`: the letter with index `6 * n + i` is the letter of
`false :: J` with index `i`, if there is one. -/
public lemma getElem?_pword_index (n : ℕ) (J : List Bool) (i : ℕ) :
    (pword n J)[6 * n + i]? = (false :: J)[i]? := by
  induction n with
  | zero => simp [pword]
  | succ n ih =>
    rw [pword_succ, show 6 * (n + 1) + i = 6 * n + i + 6 by ring]
    simpa only [List.getElem?_cons_succ] using ih

/-! ### Running the first machine -/

/- Access to the register of the first machine. -/
private def lens₁ : SimLens (EvReg k₁ k₂ Q₁ Q₂) k₁ Q₁ :=
  ⟨fun r => r.1, fun r m => (m, r.2), fun _ _ => rfl, fun _ _ _ => rfl⟩

/- Access to the register of the second machine. -/
private def lens₂ : SimLens (EvReg k₁ k₂ Q₁ Q₂) k₂ Q₂ :=
  ⟨fun r => r.2.1, fun r m => (r.1, m, r.2.2), fun _ _ => rfl, fun _ _ _ => rfl⟩

/- The program running the first machine on `1^n`, where `n` is the length of the input. -/
private noncomputable def run₁ (tm : MultiTapeTM k₁ Bool Q₁) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  simP tm lens₁ EvK.w1 .cap (fun _ i _ => i.map fun _ => true)
    (.act fun r _ _ => ⟨r, fun _ => .keep, r.1.2.2, none⟩) rewindP

private lemma exec_run₁ {tm : MultiTapeTM k₁ Bool Q₁} {w : List Bool} {s₁ : ℕ}
    (h : tm.Computes (List.replicate x.length true) w)
    (hs : tm.RunsInSpace (List.replicate x.length true) s₁) (hB : 2 * s₁ + 1 ≤ B) {r : EvCtl}
    {s : EvS} (hF : s.Fits B) (hcap : s.cap = []) (hw : w.length ≤ B) :
    Exec x B (run₁ tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (st r s 1)
      (st r { s with cap := w.reverse } 1) := by
  have hlen : (List.replicate x.length true).length = x.length := List.length_replicate
  have key := exec_simP (tm := tm) (ℓ := (lens₁ : SimLens (EvReg k₁ k₂ Q₁ Q₂) k₁ Q₁))
    (w := EvK.w1) (cap := .cap) (B := B) (x := x) (v := List.replicate x.length true)
    (vs := fun _ i _ => i.map fun _ => true)
    (vm := .act fun r _ _ => ⟨r, fun _ => .keep, r.1.2.2, none⟩) (vr := rewindP)
    (b := fun p => st r s ⟨p.val, by have := p.isLt; omega⟩)
    (fun a b h => EvK.w1.inj h) (fun _ => by simp) (fun p => st_fits.mpr hF)
    (fun p m W o => by
      change (inputAt x _).map _ = _
      have hp := p.isLt
      by_cases h0 : p.val = 0
      · simp [inputAt, h0, simStore, st]
      · by_cases h1 : p.val ≤ x.length
        · have h2 : p.val - 1 < x.length := by omega
          simp [inputAt, h0, simStore, st, h2]
        · have h2 : ¬ p.val - 1 < x.length := by omega
          simp [inputAt, h0, simStore, st, h2])
    (fun p m W o hfit => by
      refine exec_act hfit (fun k => hfit k) (Store.ext rfl rfl ?_ (List.append_nil _))
      refine Fin.ext ?_
      have h1 := val_moveInputPos_eq p m.2.2
      have h2 := val_moveInputPos_eq (⟨p.val, by have := p.isLt; omega⟩ : Fin (x.length + 2)) m.2.2
      have h3 : ((List.replicate x.length true).length : ℤ) = x.length := by rw [hlen]
      change (moveInputPos (⟨p.val, by have := p.isLt; omega⟩ : Fin (x.length + 2)) m.2.2).val =
        (moveInputPos p m.2.2).val
      dsimp only at h2
      omega)
    (fun p m W o hfit => by
      refine (exec_rewindP hfit).congr rfl (Store.ext rfl rfl (Fin.ext ?_) rfl)
      simp [simStore, st])
    hs hB h (o := []) (by simpa using hw) (idle k₁ Q₁)
  refine key.congr ?_ ?_
  · refine Store.ext rfl (funext fun k => ?_) (Fin.ext (by simp [simStore, st])) rfl
    cases k with
    | w1 a => rw [simStore_w (fun a b h => EvK.w1.inj h)]; rfl
    | cap => rw [simStore_cap (fun _ => by simp)]; exact hcap
    | _ => rw [simStore_other (fun _ => by simp) (by simp)]; rfl
  · refine Store.ext rfl (funext fun k => ?_) (Fin.ext (by simp [simStore, st])) rfl
    cases k with
    | w1 a => rw [simStore_w (fun a b h => EvK.w1.inj h)]; rfl
    | cap => rw [simStore_cap (fun _ => by simp)]; simp
    | _ => rw [simStore_other (fun _ => by simp) (by simp)]; rfl

/-! ### Running the second machine -/

/- The symbol of the word `pword n J` under the virtual input head. -/
private def vsym : EvReg k₁ k₂ Q₁ Q₂ → Option Bool → (EvK k₁ k₂ → Option Bool) → Option Bool :=
  fun r i t =>
    if r.2.2.left then none
    else if i.isSome then some (decide (r.2.2.e ≠ 5))
    else if r.2.2.e = 0 then some false
    else t .jr

/- The first half of a move of the virtual input head on `pword n J`. -/
private def vmove : EvReg k₁ k₂ Q₁ Q₂ → Option Bool → (EvK k₁ k₂ → Option Bool) →
    Act (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  fun r i t =>
    match r.2.1.2.2 with
    | .zero => ⟨r, fun _ => .keep, 0, none⟩
    | .pos =>
      if r.2.2.left then
        ⟨(r.1, r.2.1, { r.2.2 with left := false, e := 0 }), fun _ => .keep, 1, none⟩
      else if i.isSome then
        if r.2.2.e = 5 then ⟨(r.1, r.2.1, { r.2.2 with e := 0 }), fun _ => .keep, 1, none⟩
        else ⟨(r.1, r.2.1, { r.2.2 with e := r.2.2.e + 1 }), fun _ => .keep, 0, none⟩
      else if r.2.2.e = 0 then
        ⟨(r.1, r.2.1, { r.2.2 with e := 1 }), fun _ => .keep, 0, none⟩
      else ⟨r, fun k => if k = .jr then .pop else if k = .jl then (t .jr).elim .keep .push
        else .keep, 0, none⟩
    | .neg =>
      if r.2.2.left then ⟨r, fun _ => .keep, 0, none⟩
      else if r.2.2.e = 0 then
        ⟨(r.1, r.2.1, { r.2.2 with e := 5, chk := true }), fun _ => .keep, -1, none⟩
      else if i.isSome then
        ⟨(r.1, r.2.1, { r.2.2 with e := r.2.2.e - 1 }), fun _ => .keep, 0, none⟩
      else if (t .jl).isNone then
        ⟨(r.1, r.2.1, { r.2.2 with e := 0 }), fun _ => .keep, 0, none⟩
      else ⟨r, fun k => if k = .jl then .pop else if k = .jr then (t .jl).elim .keep .push
        else .keep, 0, none⟩

/- The second half of a move of the virtual input head: testing for the left boundary. -/
private def vtest :
    EvReg k₁ k₂ Q₁ Q₂ → Option Bool → (EvK k₁ k₂ → Option Bool) → EvReg k₁ k₂ Q₁ Q₂ :=
  fun r i _ => (r.1, r.2.1,
    { r.2.2 with left := if r.2.2.chk then i.isNone else r.2.2.left, chk := false })

/- The program running the second machine on `pword n J`, where `n` is the length of the input and
`J` is on the stack `jr`. -/
private noncomputable def run₂ (tm : MultiTapeTM k₂ Bool Q₂) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  simP tm lens₂ EvK.w2 .cap vsym (.act vmove ;; regP vtest)
    (moveAll .jl .jr ;; rewindP ;;
      regP fun r _ _ => (r.1, r.2.1, { r.2.2 with e := 0, left := false, chk := false }))

/- The store with the virtual input head at residue `e`, input head `q` and position `t` in the
index. -/
private def vst (r : EvCtl) (s : EvS) (J : List Bool) (e : Fin 6) (left chk : Bool)
    (q : Fin (x.length + 2)) (t : ℕ) : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x :=
  st { r with e := e, left := left, chk := chk }
    { s with jl := (J.take t).reverse, jr := J.drop t } q

/- The store for each position of the virtual input head on `pword n J`. -/
private def vbase (r : EvCtl) (s : EvS) (J : List Bool) (p : ℕ) :
    Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x :=
  if p = 0 then vst r s J 5 true false 0 0
  else if p ≤ 6 * x.length then
    vst r s J ⟨(p - 1) % 6, Nat.mod_lt _ (by omega)⟩ false false
      ⟨min ((p - 1) / 6 + 1) (x.length + 1), by omega⟩ 0
  else vst r s J (if p = 6 * x.length + 1 then 0 else 1) false false
    ⟨x.length + 1, by omega⟩ (p - (6 * x.length + 2))

section VBase

variable (r : EvCtl) (s : EvS) (J : List Bool)

private lemma vbase_zero : (vbase r s J 0 : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
    vst r s J 5 true false 0 0 := by
  simp [vbase]

private lemma vbase_group {i : ℕ} (hi : i < x.length) (e : Fin 6) :
    (vbase r s J (6 * i + e + 1) : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
      vst r s J e false false ⟨i + 1, by omega⟩ 0 := by
  have he := e.isLt
  unfold vbase
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  · refine Fin.ext ?_
    simp only [Nat.add_sub_cancel]
    omega
  · refine Fin.ext ?_
    simp only [Nat.add_sub_cancel]
    omega

private lemma vbase_sep : (vbase r s J (6 * x.length + 1) :
    Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
      vst r s J 0 false false ⟨x.length + 1, by omega⟩ 0 := by
  unfold vbase
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  congr 1
  omega

private lemma vbase_index (t : ℕ) : (vbase r s J (6 * x.length + 2 + t) :
    Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
      vst r s J 1 false false ⟨x.length + 1, by omega⟩ t := by
  unfold vbase
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

private lemma vbase_five {i : ℕ} (hi : i ≤ x.length) : (vbase r s J (6 * i) :
    Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
      vst r s J 5 (decide (i = 0)) false ⟨i, by omega⟩ 0 := by
  cases i with
  | zero => exact vbase_zero r s J
  | succ i => simpa [show 6 * (i + 1) = 6 * i + (5 : Fin 6) + 1 by simp; ring] using
      vbase_group r s J (by omega : i < x.length) 5

private lemma vbase_one {i : ℕ} (hi : i ≤ x.length) : (vbase r s J (6 * i + 1) :
    Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
      vst r s J 0 false false ⟨i + 1, by omega⟩ 0 := by
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · exact vbase_group r s J h 0
  · exact vbase_sep r s J

/- The four kinds of positions of the virtual input head. -/
private lemma vcases {n p : ℕ} (hp : p ≤ 6 * n + 2 + J.length) :
    p = 0 ∨ (∃ i < n, ∃ e : Fin 6, p = 6 * i + e + 1) ∨ p = 6 * n + 1 ∨
      ∃ t ≤ J.length, p = 6 * n + 2 + t := by
  by_cases h0 : p = 0
  · exact .inl h0
  · by_cases h1 : p ≤ 6 * n
    · refine .inr (.inl ⟨(p - 1) / 6, by omega, ⟨(p - 1) % 6, Nat.mod_lt _ (by omega)⟩, ?_⟩)
      simp only
      omega
    · by_cases h2 : p = 6 * n + 1
      · exact .inr (.inr (.inl h2))
      · exact .inr (.inr (.inr ⟨p - (6 * n + 2), by omega, by omega⟩))

end VBase

section VMove

variable {r : EvCtl} {s : EvS} {J : List Bool} {m : SimReg k₂ Q₂} {W : SimKey k₂ → List Bool}
  {o : List Bool}

/- The store running the second machine, with the virtual input head as in `vst`. -/
private noncomputable def simV (r : EvCtl) (s : EvS) (J : List Bool) (m : SimReg k₂ Q₂)
    (W : SimKey k₂ → List Bool) (o : List Bool) (e : Fin 6) (left chk : Bool)
    (q : Fin (x.length + 2)) (t : ℕ) : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x :=
  simStore lens₂ EvK.w2 .cap (vst r s J e left chk q t) m W o

private lemma simV_stk (e : Fin 6) (left chk : Bool) (q : Fin (x.length + 2)) (t : ℕ)
    (k : EvK k₁ k₂) :
    (simV r s J m W o e left chk q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).stk k =
      match k with
      | .w2 a => W a
      | .cap => o
      | .jl => (J.take t).reverse
      | .jr => J.drop t
      | k => (s.stk : EvK k₁ k₂ → List Bool) k := by
  unfold simV
  cases k with
  | w2 a => rw [simStore_w (fun a b h => EvK.w2.inj h)]
  | cap => rw [simStore_cap (fun _ => by simp)]
  | _ => rw [simStore_other (fun _ => by simp) (by simp)]; rfl

private lemma simV_reg (e : Fin 6) (left chk : Bool) (q : Fin (x.length + 2)) (t : ℕ) :
    (simV r s J m W o e left chk q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).reg =
      (idle k₁ Q₁, m, { r with e := e, left := left, chk := chk }) := rfl

private lemma simV_fits (hs : s.Fits B) (hJ : J.length ≤ B) {e e' : Fin 6} {l l' c c' : Bool}
    {q q' : Fin (x.length + 2)} {t t' : ℕ}
    (h : (simV r s J m W o e l c q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B) :
    (simV r s J m W o e' l' c' q' t' : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B := by
  intro k
  have h0 := h k
  have h1 := (st_fits (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) (r := r) (p := q)).mpr hs k
  rw [simV_stk] at h0 ⊢
  cases k with
  | w2 a => exact h0
  | cap => exact h0
  | jl => simp; omega
  | jr => simp; omega
  | _ => exact h1

private lemma simV_vsym (e : Fin 6) (left chk : Bool) (q : Fin (x.length + 2)) (t : ℕ) :
    (simV r s J m W o e left chk q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).eval vsym =
      if left then none else if (inputAt x q).isSome then some (decide (e ≠ 5))
        else if e = 0 then some false else (J.drop t).head? := by
  unfold Store.eval vsym
  beta_reduce
  rw [simV_stk]
  rfl

private lemma exec_vtest {e : Fin 6} {left chk : Bool} {q : Fin (x.length + 2)} {t : ℕ}
    (h : (simV r s J m W o e left chk q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B) :
    Exec x B (regP vtest)
      (simV r s J m W o e left chk q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)
      (simV r s J m W o e (if chk then (inputAt x q).isNone else left) false q t) :=
  (exec_regP h).congr rfl rfl

/- One step of `vmove`, given its value on the store. -/
private lemma exec_vmove {e e' : Fin 6} {l l' c' : Bool} {q q' : Fin (x.length + 2)} {t t' : ℕ}
    {d : SignType} {g : EvK k₁ k₂ → StackOp} (hs : s.Fits B) (hJ : J.length ≤ B)
    (h : (simV r s J m W o e l false q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B)
    (hv : (simV r s J m W o e l false q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).eval vmove =
      ⟨(idle k₁ Q₁, m, { r with e := e', left := l', chk := c' }), g, d, none⟩)
    (hq : moveInputPos q d = q')
    (hg : ∀ k, (g k).apply ((simV r s J m W o e l false q t :
      Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).stk k) = (simV r s J m W o e' l' c' q' t' :
        Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).stk k) :
    Exec x B (.act vmove ;; regP vtest)
      (simV r s J m W o e l false q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)
      (simV r s J m W o e' (if c' then (inputAt x q').isNone else l') false q' t') := by
  refine .seq (exec_act (T := simV r s J m W o e' l' c' q' t') h (simV_fits hs hJ h) ?_)
    (exec_vtest (simV_fits hs hJ h))
  rw [hv]
  exact Store.ext rfl (funext hg) hq (List.append_nil _)

/- The position after a move of the virtual input head on `pword n J`. -/
private def vnext (N p : ℕ) : SignType → ℕ
  | .zero => p
  | .pos => if p = N + 1 then p else p + 1
  | .neg => p - 1

private lemma exec_vmoves (hs : s.Fits B) (hJ : J.length ≤ B) {p : ℕ}
    (hp : p ≤ 6 * x.length + 2 + J.length)
    (h : (simStore lens₂ EvK.w2 .cap (vbase r s J p) m W o :
      Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B) :
    Exec x B (.act vmove ;; regP vtest)
      (simStore lens₂ EvK.w2 .cap (vbase r s J p) m W o :
        Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)
      (simStore lens₂ EvK.w2 .cap (vbase r s J (vnext (6 * x.length + 1 + J.length) p m.2.2))
        m W o) := by
  have hzero : ∀ (e : Fin 6) (l : Bool) (q : Fin (x.length + 2)) (t : ℕ), m.2.2 = .zero →
      (simV r s J m W o e l false q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B →
      Exec x B (.act vmove ;; regP vtest)
        (simV r s J m W o e l false q t : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)
        (simV r s J m W o e l false q t) := by
    intro e l q t hd h
    refine exec_vmove (c' := false) (l' := l) (q' := q) (g := fun _ => .keep) (d := 0) hs hJ h ?_
      (moveInputPos_zero _) (fun _ => rfl)
    unfold Store.eval vmove
    rw [simV_reg]
    simp [hd]
  have hsome : ∀ q : Fin (x.length + 2), 1 ≤ q.val → q.val ≤ x.length →
      (inputAt x q).isSome = true := fun q h1 h2 => inputAt_isSome.mpr ⟨h1, h2⟩
  have hnone : ∀ q : Fin (x.length + 2), q.val = 0 ∨ q.val = x.length + 1 →
      inputAt x q = none := fun q h => inputAt_eq_none.mpr h
  have htake : ∀ t (ht : t < J.length), (J.take (t + 1)).reverse = J[t] :: (J.take t).reverse := by
    intro t ht
    rw [List.take_add_one, List.getElem?_eq_getElem ht]
    simp
  have hdrop : ∀ t (ht : t < J.length), J.drop t = J[t] :: J.drop (t + 1) := fun t ht =>
    List.drop_eq_getElem_cons ht
  rcases vcases (J := J) hp with rfl | ⟨i, hi, e, rfl⟩ | rfl | ⟨t, ht, rfl⟩
  · -- the left boundary
    cases hd : m.2.2 with
    | zero =>
      rw [vnext, vbase_zero] at *
      exact hzero _ _ _ _ hd h
    | neg =>
      rw [vnext, vbase_zero] at *
      refine exec_vmove (c' := false) (l' := true) (g := fun _ => .keep) (d := 0) hs hJ h ?_
        (moveInputPos_zero _) (fun _ => rfl)
      unfold Store.eval vmove
      rw [simV_reg]
      simp [hd]
    | pos =>
      have h1 := vbase_one (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) r s J (x := x) (i := 0)
        (by omega)
      rw [vnext, ite_eq_right (by omega), vbase_zero] at *
      simp only [Nat.mul_zero, Nat.zero_add] at h1 ⊢
      rw [h1]
      refine exec_vmove (c' := false) (l' := false) (g := fun _ => .keep) (d := 1) hs hJ h ?_
        ?_ (fun _ => rfl)
      · unfold Store.eval vmove
        rw [simV_reg]
        simp [hd]
      · refine Fin.ext ?_
        rw [val_move_pos]
        simp
  · -- a letter of a group
    have he := e.isLt
    cases hd : m.2.2 with
    | zero =>
      rw [vnext, vbase_group r s J hi] at *
      exact hzero _ _ _ _ hd h
    | neg =>
      rw [vnext, Nat.add_sub_cancel]
      by_cases he0 : e = 0
      · subst he0
        have h1 := vbase_five (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) r s J (x := x) (i := i)
          (by omega)
        simp only [Fin.val_zero, Nat.add_zero] at h h1 ⊢
        rw [h1]
        rw [vbase_one r s J (by omega)] at h ⊢
        have h2 : (inputAt x (⟨i, by omega⟩ : Fin (x.length + 2))).isNone = decide (i = 0) := by
          by_cases h0 : i = 0
          · subst h0
            rw [hnone _ (.inl rfl)]
            simp
          · have := hsome ⟨i, by omega⟩ (by simp; omega) (by simp; omega)
            simp only [h0, decide_false]
            rw [Option.isNone_eq_false_iff]
            exact this
        rw [← h2]
        refine exec_vmove (c' := true) (l' := false) (g := fun _ => .keep) (d := -1) hs hJ h ?_
          ?_ (fun _ => rfl)
        · unfold Store.eval vmove
          rw [simV_reg]
          simp [hd]
        · refine Fin.ext ?_
          rw [val_move_neg]
          simp
      · have he' : 1 ≤ e.val := Nat.one_le_iff_ne_zero.mpr fun h => he0 (Fin.ext h)
        have h1 := vbase_group (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) r s J hi (e - 1)
        have h2 : (e - 1).val = e.val - 1 := by
          rw [Fin.sub_val_of_le (by rw [Fin.le_def]; exact he')]
          rfl
        rw [show 6 * i + (e - 1).val + 1 = 6 * i + e.val by omega] at h1
        rw [h1]
        rw [vbase_group r s J hi] at h ⊢
        refine exec_vmove (c' := false) (l' := false) (g := fun _ => .keep) (d := 0) hs hJ h ?_
          (moveInputPos_zero _) (fun _ => rfl)
        unfold Store.eval vmove
        rw [simV_reg]
        have h3 := hsome ⟨i + 1, by omega⟩ (by simp) (by simp; omega)
        simp only [hd, he0]
        simp [simV, simStore, vst, st, h3]
    | pos =>
      rw [vnext, ite_eq_right (by omega)]
      by_cases he5 : e = 5
      · subst he5
        have h1 := vbase_one (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) r s J (x := x)
          (i := i + 1) (by omega)
        rw [show 6 * (i + 1) + 1 = 6 * i + (5 : Fin 6).val + 1 + 1 by simp; ring] at h1
        rw [h1]
        rw [vbase_group r s J hi] at h ⊢
        refine exec_vmove (c' := false) (l' := false) (g := fun _ => .keep) (d := 1) hs hJ h ?_
          ?_ (fun _ => rfl)
        · unfold Store.eval vmove
          rw [simV_reg]
          have h3 := hsome ⟨i + 1, by omega⟩ (by simp) (by simp; omega)
          simp only [hd]
          simp [simV, simStore, vst, st, h3]
        · refine Fin.ext ?_
          rw [val_move_pos, ite_eq_right (by simp; omega)]
      · have he' : e.val < 5 := by
          rcases Nat.lt_or_ge e.val 5 with h | h
          · exact h
          · exact absurd (Fin.ext (by simp; omega)) he5
        have h2 : (e + 1).val = e.val + 1 := by
          rw [Fin.val_add_one_of_lt' (by omega)]
        have h1 := vbase_group (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) r s J hi (e + 1)
        rw [h2, ← Nat.add_assoc] at h1
        rw [h1]
        rw [vbase_group r s J hi] at h ⊢
        refine exec_vmove (c' := false) (l' := false) (g := fun _ => .keep) (d := 0) hs hJ h ?_
          (moveInputPos_zero _) (fun _ => rfl)
        unfold Store.eval vmove
        rw [simV_reg]
        have h3 := hsome ⟨i + 1, by omega⟩ (by simp) (by simp; omega)
        simp only [hd, he5]
        simp [simV, simStore, vst, st, h3]
  · -- the separator
    have hn := hnone ⟨x.length + 1, by omega⟩ (.inr rfl)
    cases hd : m.2.2 with
    | zero =>
      rw [vnext, vbase_sep] at *
      exact hzero _ _ _ _ hd h
    | neg =>
      rw [vnext, Nat.add_sub_cancel]
      rw [vbase_five r s J le_rfl]
      rw [vbase_sep r s J] at h ⊢
      have h2 : (inputAt x (⟨x.length, by omega⟩ : Fin (x.length + 2))).isNone =
          decide (x.length = 0) := by
        by_cases h0 : x.length = 0
        · rw [hnone _ (.inl h0)]
          simp [h0]
        · have := hsome ⟨x.length, by omega⟩ (by simp; omega) (by simp)
          rw [decide_eq_false h0, Option.isNone_eq_false_iff]
          exact this
      rw [← h2]
      refine exec_vmove (c' := true) (l' := false) (g := fun _ => .keep) (d := -1) hs hJ h ?_
        ?_ (fun _ => rfl)
      · unfold Store.eval vmove
        rw [simV_reg]
        simp [hd]
      · refine Fin.ext ?_
        rw [val_move_neg]
        simp
    | pos =>
      rw [vnext, ite_eq_right (by omega)]
      have h1 := vbase_index (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) (x := x) r s J 0
      rw [show 6 * x.length + 2 + 0 = 6 * x.length + 1 + 1 by ring] at h1
      rw [h1]
      rw [vbase_sep r s J] at h ⊢
      refine exec_vmove (c' := false) (l' := false) (g := fun _ => .keep) (d := 0) hs hJ h ?_
        (moveInputPos_zero _) (fun _ => rfl)
      unfold Store.eval vmove
      rw [simV_reg]
      simp only [hd]
      simp [simV, simStore, vst, st, hn]
  · -- a letter of the index
    have hn := hnone ⟨x.length + 1, by omega⟩ (.inr rfl)
    cases hd : m.2.2 with
    | zero =>
      rw [vnext, vbase_index] at *
      exact hzero _ _ _ _ hd h
    | neg =>
      rw [vnext]
      cases t with
      | zero =>
        rw [show 6 * x.length + 2 + 0 - 1 = 6 * x.length + 1 by omega, vbase_sep r s J]
        rw [vbase_index r s J] at h ⊢
        refine exec_vmove (c' := false) (l' := false) (g := fun _ => .keep) (d := 0) hs hJ h ?_
          (moveInputPos_zero _) (fun _ => rfl)
        unfold Store.eval vmove
        rw [simV_reg]
        simp only [hd, simV_stk]
        simp [simV, simStore, vst, st, hn]
      | succ t =>
        rw [show 6 * x.length + 2 + (t + 1) - 1 = 6 * x.length + 2 + t by omega,
          vbase_index r s J]
        rw [vbase_index r s J] at h ⊢
        have ht' : t < J.length := by omega
        refine exec_vmove (c' := false) (l' := false) (d := 0)
          (g := fun k => if k = .jl then .pop else if k = .jr then .push J[t] else .keep) hs hJ h ?_
          (moveInputPos_zero _) (fun k => ?_)
        · unfold Store.eval vmove
          rw [simV_reg]
          simp only [hd, simV_stk, htake t ht']
          simp [simV, simStore, vst, st, hn]
        · rw [simV_stk, simV_stk]
          cases k with
          | jl => simp only [htake t ht']; rfl
          | jr => simp only [hdrop t ht']; rfl
          | _ => rfl
    | pos =>
      rw [vnext]
      rcases Nat.lt_or_eq_of_le ht with ht' | rfl
      · rw [ite_eq_right (by omega), show 6 * x.length + 2 + t + 1 = 6 * x.length + 2 + (t + 1) by
          ring, vbase_index r s J]
        rw [vbase_index r s J] at h ⊢
        refine exec_vmove (c' := false) (l' := false) (d := 0)
          (g := fun k => if k = .jr then .pop else if k = .jl then .push J[t] else .keep) hs hJ h ?_
          (moveInputPos_zero _) (fun k => ?_)
        · unfold Store.eval vmove
          rw [simV_reg]
          simp only [hd, simV_stk]
          simp only [simV, simStore, vst, st, hn, List.head?_drop, List.getElem?_eq_getElem ht']
          simp
        · rw [simV_stk, simV_stk]
          cases k with
          | jl => simp only [htake t ht']; rfl
          | jr => simp only [hdrop t ht']; rfl
          | _ => rfl
      · rw [ite_eq_left (by omega)]
        rw [vbase_index r s J] at h ⊢
        refine exec_vmove (c' := false) (l' := false) (d := 0)
          (g := fun k => if k = .jr then .pop else .keep) hs hJ h ?_
          (moveInputPos_zero _) (fun k => ?_)
        · unfold Store.eval vmove
          rw [simV_reg]
          simp only [hd, simV_stk]
          simp [simV, simStore, vst, st, hn]
        · rw [simV_stk]
          cases k <;> simp

end VMove

private lemma vbase_eq_vst (r : EvCtl) (s : EvS) (J : List Bool) (p : ℕ) : ∃ e l q t,
    (vbase r s J p : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) = vst r s J e l false q t := by
  unfold vbase
  split_ifs
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

private lemma vbase_vsym {r : EvCtl} {s : EvS} {J : List Bool} (m : SimReg k₂ Q₂)
    (W : SimKey k₂ → List Bool) (o : List Bool) (p : Fin ((pword x.length J).length + 2)) :
    (simStore lens₂ EvK.w2 .cap (vbase r s J p.val) m W o :
      Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).eval vsym = inputAt (pword x.length J) p := by
  have hlen := length_pword x.length J
  have hp : p.val ≤ 6 * x.length + 2 + J.length := by have := p.isLt; omega
  rcases vcases (J := J) hp with h | ⟨i, hi, e, h⟩ | h | ⟨t, ht, h⟩
  · rw [h, vbase_zero]
    refine (simV_vsym _ _ _ _ _).trans ?_
    simp [inputAt, h]
  · have he := e.isLt
    rw [h, vbase_group r s J hi]
    refine (simV_vsym _ _ _ _ _).trans ?_
    have h1 : (inputAt x (⟨i + 1, by omega⟩ : Fin (x.length + 2))).isSome = true :=
      inputAt_isSome.mpr ⟨by simp, by simp; omega⟩
    rw [inputAt_eq h, getElem?_pword_group _ _ (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, h1, Option.some.injEq, decide_eq_decide]
    have h5 : e ≠ 5 ↔ e.val ≠ 5 := by
      rw [Ne, Fin.ext_iff]
      rfl
    rw [h5]
    omega
  · rw [h, vbase_sep]
    refine (simV_vsym _ _ _ _ _).trans ?_
    have h1 : inputAt x (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) = none :=
      inputAt_eq_none.mpr (.inr rfl)
    rw [inputAt_eq h, h1]
    have := getElem?_pword_index x.length J 0
    rw [Nat.add_zero] at this
    rw [this]
    simp
  · rw [h, vbase_index]
    refine (simV_vsym _ _ _ _ _).trans ?_
    have h1 : inputAt x (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) = none :=
      inputAt_eq_none.mpr (.inr rfl)
    rw [h1, inputAt_eq (x := pword x.length J) (p := p) (i := 6 * x.length + (t + 1))
      (by omega), getElem?_pword_index]
    simp

private lemma val_moveInputPos_eq_vnext {N : ℕ} (p : Fin (N + 2)) (d : SignType) :
    (moveInputPos p d).val = vnext N p.val d := by
  cases d with
  | zero => exact congrArg Fin.val (moveInputPos_zero p)
  | pos =>
    unfold vnext
    dsimp only
    split_ifs with h
    · have : p = ⟨N + 1, by omega⟩ := Fin.ext h
      rw [this]
      exact congrArg Fin.val moveInputPos_rightBoundary
    · exact congrArg Fin.val (moveInputPos_pos_of_ne_right p h)
  | neg =>
    unfold vnext
    by_cases h : p = 0
    · subst h
      exact congrArg Fin.val moveInputPos_leftBoundary
    · exact congrArg Fin.val (moveInputPos_neg_of_ne_left p h)

private lemma exec_run₂ {tm : MultiTapeTM k₂ Bool Q₂} {J w : List Bool} {s₂ : ℕ}
    (h : tm.Computes (pword x.length J) w)
    (hs : tm.RunsInSpace (pword x.length J) s₂) (hB : 2 * s₂ + 1 ≤ B) {r : EvCtl}
    {s : EvS} (hF : s.Fits B) (hcap : s.cap = []) (hjl : s.jl = []) (hjr : s.jr = J)
    (he : r.e = 0) (hl : r.left = false) (hc : r.chk = false) (hw : w.length ≤ B) :
    Exec x B (run₂ tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (st r s 1)
      (st r { s with cap := w.reverse } 1) := by
  have hlen := length_pword x.length J
  have hJ : J.length ≤ B := hjr ▸ hF.jr
  have hbase : ∀ p, (vbase r s J p : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B := by
    intro p
    obtain ⟨e, l, q, t, h⟩ := vbase_eq_vst (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) r s J p
      (x := x)
    rw [h]
    refine st_fits.mpr { hF with jl := ?_, jr := ?_ }
    · simp; omega
    · simp; omega
  have hone : (vbase r s J 1 : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
      vst r s J 0 false false 1 0 := by
    refine (vbase_one r s J (i := 0) (by omega)).trans ?_
    congr 1
  have key := exec_simP (tm := tm) (ℓ := (lens₂ : SimLens (EvReg k₁ k₂ Q₁ Q₂) k₂ Q₂))
    (w := EvK.w2) (cap := .cap) (B := B) (x := x) (v := pword x.length J)
    (vs := vsym) (vm := .act vmove ;; regP vtest)
    (vr := moveAll .jl .jr ;; rewindP ;;
      regP fun r _ _ => (r.1, r.2.1, { r.2.2 with e := 0, left := false, chk := false }))
    (b := fun p => vbase r s J p.val)
    (fun a b h => EvK.w2.inj h) (fun _ => by simp) (fun p => hbase _)
    (fun p m W o => vbase_vsym m W o p)
    (fun p m W o hfit => by
      have h1 := exec_vmoves hF hJ (p := p.val) (by have := p.isLt; omega) hfit
      have h2 : (moveInputPos p m.2.2).val = vnext (6 * x.length + 1 + J.length) p.val m.2.2 :=
        (val_moveInputPos_eq_vnext p _).trans (congrArg (fun N => vnext N p.val m.2.2) hlen)
      rw [h2]
      exact h1)
    (fun p m W o hfit => by
      have h1 : ((1 : Fin ((pword x.length J).length + 2))).val = 1 := by simp
      dsimp only at hfit ⊢
      rw [h1, hone]
      obtain ⟨e, l, q, t, h2⟩ := vbase_eq_vst (k₁ := k₁) (k₂ := k₂) (Q₁ := Q₁) (Q₂ := Q₂) r s J
        p.val (x := x)
      rw [h2] at hfit ⊢
      have h3 := exec_moveAll (a := .jl) (b := .jr) (by simp) hfit (by
        change ((simV r s J m W o e l false q t).stk .jl).length +
          ((simV r s J m W o e l false q t).stk .jr).length ≤ B
        rw [simV_stk, simV_stk]
        simp
        omega)
      have h4 := exec_rewindP h3.fits.2
      refine .seq h3 (.seq h4 ((exec_regP h4.fits.2).congr rfl ?_))
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      change (simV r s J m W o 0 false false 1 0).stk k = (((simV r s J m W o e l false q t).set
        .jr (((simV r s J m W o e l false q t).stk .jl).reverse ++
          (simV r s J m W o e l false q t).stk .jr)).set .jl []).stk k
      simp only [Store.set_stk, simV_stk]
      cases k <;> simp)
    hs hB h (o := []) (by simpa using hw) (idle k₂ Q₂)
  have h1 : ((1 : Fin ((pword x.length J).length + 2))).val = 1 := by simp
  dsimp only at key
  rw [h1, hone] at key
  have hctl : ({ r with e := 0, left := false, chk := false } : EvCtl) = r :=
    EvCtl.ext he.symm hl.symm hc.symm rfl rfl rfl rfl rfl rfl rfl rfl
  refine key.congr ?_ ?_
  · refine Store.ext ?_ (funext fun k => ?_) rfl rfl
    · change _ = (idle k₁ Q₁, idle k₂ Q₂, ({ r with e := 0, left := false, chk := false } : EvCtl))
      rw [hctl]
      rfl
    · refine Eq.trans ?_ (simV_stk 0 false false 1 0 k).symm
      cases k <;> simp [st, EvS.stk, hcap, hjl, hjr]
  · refine Store.ext ?_ (funext fun k => ?_) rfl rfl
    · change _ = (idle k₁ Q₁, idle k₂ Q₂, ({ r with e := 0, left := false, chk := false } : EvCtl))
      rw [hctl]
      rfl
    · refine Eq.trans ?_ (simV_stk 0 false false 1 0 k).symm
      cases k <;> simp [st, EvS.stk, hjl, hjr]

/-! ### Reading the description of a gate -/

/- Reading one reference: a block of the description, completed to a canonical binary word. -/
private def refP (k : EvK k₁ k₂) : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) := undelimP .d k ;; normP k

/- Changing the control part of the register. -/
private def ctlP (f : EvCtl → Option Bool → (EvK k₁ k₂ → Option Bool) → EvCtl) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  regP fun r i t => (r.1, r.2.1, f r.2.2 i t)

private lemma exec_ctlP {f : EvCtl → Option Bool → (EvK k₁ k₂ → Option Bool) → EvCtl} {r : EvCtl}
    {s : EvS} {p : Fin (x.length + 2)} (hF : s.Fits B) :
    Exec x B (ctlP f : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (st r s p)
      (st (f r (inputAt x p) fun k => (s.stk k).head?) s p) :=
  (exec_regP (st_fits.mpr hF)).congr rfl rfl

/- The program that runs the second machine and reads the description of the gate. -/
private noncomputable def descP (tm : MultiTapeTM k₂ Bool Q₂) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  run₂ tm ;; clearP .jr ;; moveAll .cap .d ;; refP .a ;;
    ctlP (fun r _ t => { r with k0 := t .a }) ;; popP .a ;;
    ctlP (fun r _ t => { r with k1 := t .a }) ;; popP .a ;;
    ctlP (fun r _ t => { r with k2 := t .a }) ;; clearP .a ;;
    .ite (fun _ _ t => (t .d).isSome)
      (ctlP (fun r _ _ => { r with has0 := true }) ;; refP .b ;;
        .ite (fun _ _ t => (t .d).isSome)
          (ctlP (fun r _ _ => { r with has1 := true }) ;; refP .c) skip) skip

/- The control part after reading the description of a gate of a given kind and with given
references. -/
private def dctl (r : EvCtl) (kind : ℕ) (refs : List ℕ) : EvCtl :=
  { r with
    k0 := (Computability.encodeNat kind).reverse[0]?
    k1 := (Computability.encodeNat kind).reverse[1]?
    k2 := (Computability.encodeNat kind).reverse[2]?
    has0 := decide (0 < refs.length)
    has1 := decide (1 < refs.length) }

/- The stack holding the reference with a given number, reversed. -/
private def refStk (refs : List ℕ) (i : ℕ) : List Bool :=
  (refs[i]?.elim [] Computability.encodeNat).reverse

private lemma exec_refP {k : EvK k₁ k₂} (hk : EvK.d ≠ k)
    {S : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x} (hS : S.Fits B) {w rest : List Bool}
    (hd : S.stk .d = delimit w ++ rest) (ha : S.stk k = []) (h : w.length + 1 ≤ B) :
    Exec x B (refP k) S ((S.set .d rest).set k
      (Computability.encodeNat (Computability.decodeNat w)).reverse) := by
  have e1 := exec_undelimP hk hS hd (by rw [ha]; simp; omega)
  have e2 := exec_normP (a := k) (w := w) e1.fits.2 (by simp [ha, hk.symm]) h
  refine (Exec.seq e1 e2).congr rfl ?_
  rw [encodeNat_decodeNat]
  refine Store.ext rfl (funext fun j => ?_) rfl rfl
  by_cases hj : j = k
  · subst hj; simp
  · by_cases hj' : j = .d
    · subst hj'; simp [hj]
    · simp [hj, hj']

private lemma exec_descP {tm : MultiTapeTM k₂ Bool Q₂} {J dsc : List Bool} {s₂ M kind : ℕ}
    {refs : List ℕ} (h : tm.Computes (pword x.length J) dsc)
    (hs : tm.RunsInSpace (pword x.length J) s₂) (hdsc : bitDecode dsc = some (kind, refs))
    (hkind : kind < 8) (hlen : refs.length ≤ 2) (hrefs : ∀ ρ ∈ refs, ρ < 2 ^ M)
    (hB : 2 * s₂ + 1 ≤ B) (hB' : 4 * M + 9 ≤ B) {mode : Option Bool} {dir ud : Bool} {s : EvS}
    (hF : s.Fits B) (hcap : s.cap = []) (hjl : s.jl = []) (hjr : s.jr = J) (hd : s.d = [])
    (ha : s.a = []) (hb : s.b = []) (hc : s.c = []) :
    Exec x B (descP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
      (st { ctl mode with dir := dir, ud := ud } s 1)
      (st (dctl { ctl mode with dir := dir, ud := ud } kind refs)
        { s with jr := [], b := refStk refs 0, c := refStk refs 1 } 1) := by
  obtain ⟨bk, bs, rfl, hbk, hbs⟩ := exists_blocks_of_bitDecode hdsc
  have hnorm : ∀ w : List Bool, w.length ≤
      (Computability.encodeNat (Computability.decodeNat w)).length := by
    intro w
    rw [encodeNat_decodeNat]
    unfold normBits
    split_ifs <;> simp
  have hbk3 : bk.length ≤ 3 := (hnorm bk).trans (by
    rw [hbk]; exact length_encodeNat_le_iff.mpr (by omega))
  have hbsM : ∀ w ∈ bs, w.length ≤ M := fun w hw => (hnorm w).trans
    (length_encodeNat_le_iff.mpr (hrefs _ (by rw [← hbs]; exact List.mem_map_of_mem hw)))
  have hbl : bs.length ≤ 2 := by rw [← hbs] at hlen; simpa using hlen
  have hdlen : (delimit bk ++ (bs.map delimit).flatten).length ≤ B := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · simp; omega
    · have h0 := hbsM b0 (by simp)
      simp; omega
    · have h0 := hbsM b0 (by simp)
      have h1 := hbsM b1 (by simp)
      simp; omega
    · simp at hbl
  set r₀ : EvCtl := { ctl mode with dir := dir, ud := ud } with hr₀
  set K := (Computability.encodeNat kind).reverse with hK
  have e1 := exec_run₂ (k₁ := k₁) (Q₁ := Q₁) h hs hB (r := r₀) hF hcap hjl hjr rfl rfl rfl hdlen
  have e2 := exec_clearP (a := .jr) e1.fits.2
  simp only [set_jr] at e2
  have e3 := exec_moveAll (a := .cap) (b := .d) (by simp) e2.fits.2
    (by simp only [st_cap, st_d, hd, List.length_reverse, List.length_nil]; omega)
  simp only [st_cap, st_d, List.reverse_reverse, set_d, set_cap] at e3
  have e4 := exec_refP (k := .a) (by simp) e3.fits.2 (w := bk) (rest := (bs.map delimit).flatten)
    (by simp only [st_d, hd, List.append_nil]) (by simp only [st_a, ha]) (by omega)
  simp only [set_d, set_a, hbk] at e4
  have e5 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂)
    (f := fun r _ t => { r with k0 := t .a }) (st_fits.mp e4.fits.2) (x := x)
    (r := r₀) (p := 1)
  have e6 := exec_popP (a := .a) e5.fits.2
  simp only [st_a, set_a] at e6
  have e7 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂)
    (f := fun r _ t => { r with k1 := t .a }) (st_fits.mp e6.fits.2) (x := x)
    (r := { r₀ with k0 := K.head? }) (p := 1)
  have e8 := exec_popP (a := .a) e7.fits.2
  simp only [st_a, set_a] at e8
  have e9 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂)
    (f := fun r _ t => { r with k2 := t .a }) (st_fits.mp e8.fits.2) (x := x)
    (r := { r₀ with k0 := K.head?, k1 := K.tail.head? }) (p := 1)
  have e10 := exec_clearP (a := .a) e9.fits.2
  simp only [set_a] at e10
  have hk0 : K.head? = K[0]? := List.head?_eq_getElem?
  have hk1 : K.tail.head? = K[1]? := by rw [List.head?_eq_getElem?, List.getElem?_tail]
  have hk2 : K.tail.tail.head? = K[2]? := by
    rw [List.head?_eq_getElem?, List.getElem?_tail, List.getElem?_tail]
  refine .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 (.seq e9
    (.seq e10 ?_)))))))))
  have hdhead : ∀ w l, (delimit w ++ l).head?.isSome = true := by
    intro w l
    cases w <;> rfl
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
  · -- no reference
    subst hbs
    have f0 := exec_skip (S := (st { r₀ with
      k0 := K.head?, k1 := K.tail.head?, k2 := K.tail.tail.head? }
      { s with jr := [], cap := [], d := [], a := [] } 1 :
        Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)) (B := B) e10.fits.2
    refine .iteF e10.fits.2 rfl (f0.congr rfl ?_)
    simp only [dctl, hk0, hk1, hk2, refStk, hb, hc, ha, hd, hcap]
    rfl
  · -- one reference
    have hb0 := hbsM b0 (by simp)
    have hd0 : (([b0].map delimit).flatten).head?.isSome = true := hdhead b0 _
    have f0 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂)
      (f := fun r _ _ => { r with has0 := true }) (st_fits.mp e10.fits.2) (x := x)
      (r := { r₀ with k0 := K.head?, k1 := K.tail.head?, k2 := K.tail.tail.head? }) (p := 1)
    have f1 := exec_refP (k := .b) (by simp) f0.fits.2 (w := b0) (rest := []) (by simp)
      (by simp only [st_b, hb]) (by omega)
    simp only [set_d, set_b] at f1
    refine .iteT f0.fits.1 hd0 (.seq f0 (.seq f1 (.iteF f1.fits.2 rfl
      ((exec_skip f1.fits.2).congr rfl ?_))))
    rw [← hbs]
    simp only [dctl, hk0, hk1, hk2, refStk, hc, ha, hd, hcap]
    rfl
  · -- two references
    have hb0 := hbsM b0 (by simp)
    have hb1 := hbsM b1 (by simp)
    have hd0 : (([b0, b1].map delimit).flatten).head?.isSome = true := hdhead b0 _
    have hd1 : (([b1].map delimit).flatten).head?.isSome = true := hdhead b1 _
    have f0 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂)
      (f := fun r _ _ => { r with has0 := true }) (st_fits.mp e10.fits.2) (x := x)
      (r := { r₀ with k0 := K.head?, k1 := K.tail.head?, k2 := K.tail.tail.head? }) (p := 1)
    have f1 := exec_refP (k := .b) (by simp) f0.fits.2 (w := b0)
      (rest := ([b1].map delimit).flatten) (by simp) (by simp only [st_b, hb]) (by omega)
    simp only [set_d, set_b] at f1
    have f2 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂)
      (f := fun r _ _ => { r with has1 := true }) (st_fits.mp f1.fits.2) (x := x)
      (r := { r₀ with
        k0 := K.head?, k1 := K.tail.head?, k2 := K.tail.tail.head?, has0 := true }) (p := 1)
    have f3 := exec_refP (k := .c) (by simp) f2.fits.2 (w := b1) (rest := [])
      (by simp) (by simp only [st_c, hc]) (by omega)
    simp only [set_d, set_c] at f3
    refine .iteT f0.fits.1 hd0 (.seq f0 (.seq f1 (.iteT f1.fits.2 hd1
      (.seq f2 (f3.congr rfl ?_)))))
    rw [← hbs]
    simp only [dctl, hk0, hk1, hk2, refStk, ha, hd, hcap]
    rfl
  · simp at hbl

/-! ### Following a path from the output gate -/

/-- **Circuits that can be evaluated with gate numbers of `M` bits.** The flat Boolean circuit `C`
with `n` inputs is well formed, that is, its gates reference only earlier gates, it has no `mod`
gates and fan-in at most two, it has at most `2 ^ M` gates and at most `2 ^ M` inputs, and
`M ≥ 1`. -/
public structure Good {n : ℕ} (C : List (ACGate n)) (M : ℕ) : Prop where
  /-- The gates reference only earlier gates. -/
  wf : WellFormedCircuit C
  /-- There are no `mod` gates. -/
  modFree : IsModFree C
  /-- The fan-in is at most two. -/
  fanIn : IsFanInLeTwo C
  /-- There are at most `2 ^ M` gates. -/
  length_le : C.length ≤ 2 ^ M
  /-- There are at most `2 ^ M` inputs. -/
  input_le : n ≤ 2 ^ M
  /-- The number `M` is at least `1`. -/
  one_le : 1 ≤ M

/- The serial description of gate `j`. -/
private def pr {n : ℕ} (C : List (ACGate n)) (j : ℕ) : ℕ × List ℕ :=
  (C[j]?.map acGateToPair).getD (5, [])

private lemma pr_eq {n : ℕ} {C : List (ACGate n)} {j : ℕ} (hj : j < C.length) :
    pr C j = acGateToPair C[j] := by
  simp [pr, List.getElem?_eq_getElem hj]

private lemma Good.kind_lt {n M : ℕ} {C : List (ACGate n)} (hC : Good C M) {j : ℕ}
    (hj : j < C.length) : (pr C j).1 < 5 := by
  have h := hC.modFree _ (List.getElem_mem hj)
  rw [pr_eq hj]
  cases hg : C[j] <;> simp [acGateToPair, hg] at h ⊢

private lemma Good.refs_length {n M : ℕ} {C : List (ACGate n)} (hC : Good C M) {j : ℕ}
    (hj : j < C.length) : (pr C j).2.length ≤ 2 := by
  have h := hC.fanIn _ (List.getElem_mem hj)
  rw [pr_eq hj]
  cases hg : C[j] <;> simp_all [acGateToPair]

private lemma Good.refs_eq {n M : ℕ} {C : List (ACGate n)} (hC : Good C M) {j : ℕ}
    (hj : j < C.length) (hk : 2 ≤ (pr C j).1) : (pr C j).2 = gateInputs C[j] := by
  have h := hC.modFree _ (List.getElem_mem hj)
  rw [pr_eq hj] at hk ⊢
  cases hg : C[j] <;> simp_all [acGateToPair, gateInputs]

private lemma Good.ref_lt {n M : ℕ} {C : List (ACGate n)} (hC : Good C M) {j : ℕ}
    (hj : j < C.length) (hk : 2 ≤ (pr C j).1) {ρ : ℕ} (hρ : ρ ∈ (pr C j).2) : ρ < j :=
  hC.wf j hj ρ (by rwa [hC.refs_eq hj hk] at hρ)

private lemma Good.ref_lt_two_pow {n M : ℕ} {C : List (ACGate n)} (hC : Good C M) {j : ℕ}
    (hj : j < C.length) : ∀ ρ ∈ (pr C j).2, ρ < 2 ^ M := by
  intro ρ hρ
  by_cases hk : 2 ≤ (pr C j).1
  · have := hC.ref_lt hj hk hρ
    have := hC.length_le
    omega
  · have h2 : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hC.one_le
    have h3 := hC.input_le
    rw [pr_eq hj] at hk hρ
    cases hg : C[j] with
    | var i =>
      simp only [hg, acGateToPair, List.mem_singleton] at hρ
      have := i.isLt
      omega
    | const b =>
      simp only [hg, acGateToPair, List.mem_singleton] at hρ
      split_ifs at hρ <;> omega
    | notGate a => simp [hg, acGateToPair] at hk
    | andGate l => simp [hg, acGateToPair] at hk
    | orGate l => simp [hg, acGateToPair] at hk
    | modGate m l => simp [hg, acGateToPair] at hk

/- The gate reached from gate `root` along a path, given with its last direction first. -/
private def idx {n : ℕ} (C : List (ACGate n)) (root : ℕ) : List Bool → ℕ
  | [] => root
  | d :: p => (pr C (idx C root p)).2.getD d.toNat 0

/- A path along references of negations, conjunctions and disjunctions. -/
private def Valid {n : ℕ} (C : List (ACGate n)) (root : ℕ) : List Bool → Prop
  | [] => root < C.length
  | d :: p => Valid C root p ∧ 2 ≤ (pr C (idx C root p)).1 ∧
      d.toNat < (pr C (idx C root p)).2.length

private lemma idx_cons_mem {n : ℕ} {C : List (ACGate n)} {root : ℕ} {d : Bool} {p : List Bool}
    (h : Valid C root (d :: p)) : idx C root (d :: p) ∈ (pr C (idx C root p)).2 := by
  rw [idx, List.getD, List.getElem?_eq_getElem h.2.2]
  exact List.getElem_mem _

private lemma Valid.idx_lt {n M : ℕ} {C : List (ACGate n)} (hC : Good C M) {root : ℕ}
    {p : List Bool} (h : Valid C root p) : idx C root p < C.length := by
  induction p with
  | nil => exact h
  | cons d p ih =>
    have h1 := ih h.1
    have h2 := hC.ref_lt h1 h.2.1 (idx_cons_mem h)
    omega

private lemma Valid.of_append {n : ℕ} {C : List (ACGate n)} {root : ℕ} {q p : List Bool}
    (h : Valid C root (q ++ p)) : Valid C root p := by
  induction q with
  | nil => exact h
  | cons d q ih => exact ih h.1

/-- **Machines that describe the gates of a circuit.** For every gate index `j` of the flat Boolean
circuit `C` with `n` inputs, the machine `tm` computes from the encoding `pword n J` of `(1^n, j)`,
where `J` is the binary form of `j`, a bitstring that decodes to the kind and the references of gate
`j` (`acGateToPair`), and all its computation paths on this input visit at most `s₂` work-tape
cells. -/
@[expose] public def Describes {n : ℕ} (tm : MultiTapeTM k₂ Bool Q₂) (C : List (ACGate n))
    (s₂ : ℕ) : Prop :=
  ∀ j (hj : j < C.length), ∃ dsc, tm.Computes (pword n (Computability.encodeNat j)) dsc ∧
    bitDecode dsc = some (acGateToPair C[j]) ∧
    tm.RunsInSpace (pword n (Computability.encodeNat j)) s₂

/- Following one more direction of the path. -/
private noncomputable def stepP (tm : MultiTapeTM k₂ Bool Q₂) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  ctlP (fun r _ t => { r with dir := (t .Q).getD false }) ;; moveOne .Q .P ;;
    .ite (fun r _ _ => r.2.2.dir) (moveAll .c .jr ;; clearP .b) (moveAll .b .jr ;; clearP .c) ;;
    ctlP (fun r _ _ => { ctl r.mode with dir := r.dir, ud := r.ud }) ;; descP tm

/- The program that describes the gate at the end of the path on the stack `P`. -/
private noncomputable def gateP (tm : MultiTapeTM k₂ Bool Q₂) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  copyP .root .tmp .jr ;; moveAll .P .Q ;; descP tm ;;
    .loop (fun _ _ t => (t .Q).isSome) (stepP tm) ;; ctlP (fun r _ _ => { r with dir := false })

section Gate

variable {tm : MultiTapeTM k₂ Bool Q₂} {C : List (ACGate x.length)} {s₂ M root : ℕ}
  {mode : Option Bool} {ud : Bool}

/- The store holding the description of the gate at the end of the path `p`, with the directions
`q` still to follow. -/
private def gst (C : List (ACGate x.length)) (root : ℕ) (mode : Option Bool) (dir ud : Bool)
    (p q : List Bool) : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x :=
  st (dctl { ctl mode with dir := dir, ud := ud } (pr C (idx C root p)).1
      (pr C (idx C root p)).2)
    { root := Computability.encodeNat root, b := refStk (pr C (idx C root p)).2 0,
      c := refStk (pr C (idx C root p)).2 1, P := p, Q := q } 1

private lemma refStk_length {refs : List ℕ} (h : ∀ ρ ∈ refs, ρ < 2 ^ M) (i : ℕ) :
    (refStk refs i).length ≤ M := by
  unfold refStk
  rw [List.length_reverse]
  cases hi : refs[i]? with
  | none => simp
  | some ρ => exact length_encodeNat_le_iff.mpr (h ρ (List.mem_of_getElem? hi))

private lemma exec_descP_at (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {j : ℕ} (hj : j < C.length) {dir : Bool} {R p q : List Bool}
    (hR : R.length ≤ B) (hp : p.length ≤ B) (hq : q.length ≤ B) :
    Exec x B (descP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
      (st { ctl mode with dir := dir, ud := ud }
        { root := R, jr := Computability.encodeNat j, P := p, Q := q } 1)
      (st (dctl { ctl mode with dir := dir, ud := ud } (pr C j).1 (pr C j).2)
        { root := R, b := refStk (pr C j).2 0, c := refStk (pr C j).2 1, P := p, Q := q } 1) := by
  obtain ⟨dsc, h1, h2, h3⟩ := htm j hj
  rw [← pr_eq hj] at h2
  have hjM : j.size ≤ M := Nat.size_le.mpr (hj.trans_le hC.length_le)
  refine exec_descP (J := Computability.encodeNat j) (kind := (pr C j).1) (refs := (pr C j).2)
    h1 h3 h2 (by have := hC.kind_lt hj; omega)
    (hC.refs_length hj) (hC.ref_lt_two_pow hj) hB hB' ?_ rfl rfl rfl rfl rfl rfl rfl
  constructor <;> simp <;> omega

private lemma exec_stepP (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) (hroot : root < 2 ^ M) {dir d : Bool} {p q : List Bool}
    (hv : Valid C root (d :: p)) (hpq : p.length + q.length + 1 ≤ B) :
    Exec x B (stepP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (gst C root mode dir ud p (d :: q))
      (gst C root mode d ud (d :: p) q) := by
  have hj := hv.1.idx_lt hC
  have hj' := hv.idx_lt hC
  have hR : (Computability.encodeNat root).length ≤ M := length_encodeNat_le_iff.mpr hroot
  have hrl := refStk_length (hC.ref_lt_two_pow hj)
  set refs := (pr C (idx C root p)).2 with hrefs
  have hRs : root.size ≤ M := Nat.size_le.mpr hroot
  have hF : EvS.Fits
      { root := Computability.encodeNat root, b := refStk refs 0, c := refStk refs 1, P := p,
        Q := d :: q } B := by
    have h0 := hrl 0
    have h1 := hrl 1
    constructor <;> simp <;> omega
  have e1 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂) (x := x) (p := 1)
    (r := dctl { ctl mode with dir := dir, ud := ud } (pr C (idx C root p)).1 refs)
    (f := fun r _ t => { r with dir := (t .Q).getD false }) hF
  have e2 := exec_moveOne (a := .Q) (b := .P) (by simp) e1.fits.2 (c := d) (l := q)
    (by simp only [st_Q]) (by simp only [st_P]; omega)
  simp only [st_P, set_P, set_Q] at e2
  have hidx : refStk refs d.toNat = (Computability.encodeNat (idx C root (d :: p))).reverse := by
    rw [refStk, idx, List.getD, List.getElem?_eq_getElem hv.2.2]
    rfl
  have e3 : Exec x B (.ite (fun r _ _ => r.2.2.dir) (moveAll .c .jr ;; clearP .b)
      (moveAll .b .jr ;; clearP .c) : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
      (st { dctl { ctl mode with dir := dir, ud := ud } (pr C (idx C root p)).1 refs with
          dir := d }
        { root := Computability.encodeNat root, b := refStk refs 0, c := refStk refs 1,
          P := d :: p, Q := q } 1)
      (st { dctl { ctl mode with dir := dir, ud := ud } (pr C (idx C root p)).1 refs with
          dir := d }
        { root := Computability.encodeNat root,
          jr := Computability.encodeNat (idx C root (d :: p)), P := d :: p, Q := q } 1) := by
    have h0 := hrl 0
    have h1 := hrl 1
    cases d with
    | true =>
      have f1 := exec_moveAll (a := .c) (b := .jr) (by simp) e2.fits.2
        (by simp only [st_c, st_jr]; simp; omega)
      simp only [st_c, st_jr, set_jr, set_c] at f1
      have f2 := exec_clearP (a := .b) f1.fits.2
      simp only [set_b] at f2
      refine .iteT e2.fits.2 rfl ((Exec.seq f1 f2).congr rfl ?_)
      have h2 : (refStk refs 1).reverse ++ [] =
          Computability.encodeNat (idx C root (true :: p)) := by
        rw [show refStk refs 1 = (Computability.encodeNat (idx C root (true :: p))).reverse from
          hidx, List.reverse_reverse, List.append_nil]
      rw [h2]
      rfl
    | false =>
      have f1 := exec_moveAll (a := .b) (b := .jr) (by simp) e2.fits.2
        (by simp only [st_b, st_jr]; simp; omega)
      simp only [st_b, st_jr, set_jr, set_b] at f1
      have f2 := exec_clearP (a := .c) f1.fits.2
      simp only [set_c] at f2
      refine .iteF e2.fits.2 rfl ((Exec.seq f1 f2).congr rfl ?_)
      have h2 : (refStk refs 0).reverse ++ [] =
          Computability.encodeNat (idx C root (false :: p)) := by
        rw [show refStk refs 0 = (Computability.encodeNat (idx C root (false :: p))).reverse from
          hidx, List.reverse_reverse, List.append_nil]
      rw [h2]
      rfl
  have e4 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂) (x := x) (p := 1)
    (r := { dctl { ctl mode with dir := dir, ud := ud } (pr C (idx C root p)).1 refs with
        dir := d })
    (f := fun r _ _ => { ctl r.mode with dir := r.dir, ud := r.ud }) (st_fits.mp e3.fits.2)
  have e5 := exec_descP_at (k₁ := k₁) (Q₁ := Q₁) (mode := mode) (ud := ud) (dir := d) hC htm hB hB'
    hj' (R := Computability.encodeNat root) (p := d :: p) (q := q) (by omega) (by simp; omega)
    (by omega)
  exact .seq e1 (.seq e2 (.seq e3 (.seq e4 e5)))

/- **The gate at the end of a path.** The program `gateP` describes the gate reached from the
output gate along the path on the stack `P`, and keeps the path. -/
private lemma exec_gateP (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {p : List Bool} (hv : Valid C root p) (hp : p.length ≤ B) :
    Exec x B (gateP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
      (st { ctl mode with ud := ud } { root := Computability.encodeNat root, P := p } 1)
      (gst C root mode false ud p []) := by
  have hroot : root < C.length := Valid.of_append (q := p) (p := []) (by simpa using hv)
  have hroot' : root < 2 ^ M := hroot.trans_le hC.length_le
  have hR : (Computability.encodeNat root).length ≤ M := length_encodeNat_le_iff.mpr hroot'
  have hRs : root.size ≤ M := Nat.size_le.mpr hroot'
  have hF : EvS.Fits { root := Computability.encodeNat root, P := p } B := by
    constructor <;> simp <;> omega
  have e1 := exec_copyP (K := EvK k₁ k₂) (a := .root) (t := .tmp) (b := .jr) (by simp) (by simp)
    (by simp) (st_fits (Q₁ := Q₁) (Q₂ := Q₂) (x := x) (p := 1)
      (r := { ctl mode with ud := ud }).mpr hF) rfl (by simp only [st_root, st_jr]; simp; omega)
  simp only [st_root, st_jr, List.append_nil, set_jr] at e1
  have e2 := exec_moveAll (a := .P) (b := .Q) (by simp) e1.fits.2
    (by simp only [st_P, st_Q]; simpa using hp)
  simp only [st_P, st_Q, List.append_nil, set_Q, set_P] at e2
  have e3 := exec_descP_at (k₁ := k₁) (Q₁ := Q₁) (mode := mode) (ud := ud) (dir := false) hC htm hB
    hB' hroot (R := Computability.encodeNat root) (p := []) (q := p.reverse) (by omega) (by simp)
    (by simpa using hp)
  have hloop : ∀ (q p₁ : List Bool) (dir : Bool), Valid C root (q.reverse ++ p₁) →
      p₁.length + q.length ≤ B →
      (gst C root mode dir ud p₁ q : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B →
      ∃ dir', Exec x B (.loop (fun _ _ t => (t .Q).isSome) (stepP tm) :
        Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (gst C root mode dir ud p₁ q)
        (gst C root mode dir' ud (q.reverse ++ p₁) []) := by
    intro q
    induction q with
    | nil => exact fun p₁ dir _ _ h => ⟨dir, .loopF h rfl⟩
    | cons d q ih =>
      intro p₁ dir hv hl h
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hv
      simp only [List.length_cons] at hl
      have f1 := exec_stepP (k₁ := k₁) (Q₁ := Q₁) (mode := mode) (ud := ud) (dir := dir) hC htm hB
        hB' hroot' hv.of_append (q := q) (by omega)
      obtain ⟨dir', f2⟩ := ih (d :: p₁) d hv (by simp; omega) f1.fits.2
      refine ⟨dir', .loopT h rfl f1 ?_⟩
      simpa using f2
  obtain ⟨dir', e4⟩ := hloop p.reverse [] false (by simpa using hv) (by simpa using hp) e3.fits.2
  simp only [List.reverse_reverse, List.append_nil] at e4
  have e5 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂) (x := x) (p := 1)
    (r := dctl { ctl mode with dir := dir', ud := ud } (pr C (idx C root p)).1
      (pr C (idx C root p)).2)
    (f := fun r _ _ => { r with dir := false }) (st_fits.mp e4.fits.2)
  exact .seq e1 (.seq e2 (.seq e3 (.seq e4 e5)))

end Gate

/-! ### Depth-first evaluation -/

/- The kind of the described gate. -/
private def EvCtl.kind (r : EvCtl) : ℕ :=
  if r.k0 = none then 0
  else if r.k1 = none then 1
  else if r.k1 = some true then 3
  else if r.k2 = none then 2
  else 4

private lemma kind_dctl (r : EvCtl) {kind : ℕ} (h : kind < 5) (refs : List ℕ) :
    (dctl r kind refs).kind = kind := by
  have h' : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl <;> rfl

/- Reading the input letter whose number is the first reference. -/
private def varP : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  moveAll .b .a ;; .loop (fun _ _ t => (t .a).isSome) (decP .a .tmp ;; moveP 1) ;;
    ctlP (fun r i _ => { r with mode := some (i == some true) }) ;; rewindP

/- One step of the evaluation when a gate is to be evaluated. -/
private def downP : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  .ite (fun r _ _ => decide (r.2.2.kind = 0)) varP <|
    .ite (fun r _ _ => decide (r.2.2.kind = 1))
      (ctlP fun r _ t => { r with mode := some (t .b).isSome }) <|
      .ite (fun r _ _ => r.2.2.has0) (pushP .P fun _ _ _ => false)
        (ctlP fun r _ _ => { r with mode := some (decide (r.kind = 3)) })

/- One step of the evaluation when a gate has been evaluated. -/
private def upP : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  .ite (fun r _ _ => decide (r.2.2.kind = 2))
    (ctlP fun r _ _ => { r with mode := r.mode.map (!·) }) <|
    .ite (fun r _ _ => !r.2.2.ud && r.2.2.has1 && (r.2.2.mode == some (decide (r.2.2.kind = 3))))
      (pushP .P (fun _ _ _ => true) ;; ctlP fun r _ _ => { r with mode := none }) skip

/- One step of the evaluation. -/
private noncomputable def bodyP (tm : MultiTapeTM k₂ Bool Q₂) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  .ite (fun r _ _ => r.2.2.mode.isSome)
    (ctlP (fun r _ t => { r with ud := (t .P).getD false }) ;; popP .P ;; gateP tm ;; upP)
    (gateP tm ;; downP) ;;
    clearP .b ;; clearP .c ;; ctlP fun r _ _ => ctl r.mode

/- The evaluation of the circuit. -/
private noncomputable def dfsP (tm : MultiTapeTM k₂ Bool Q₂) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  .loop (fun r _ t => r.2.2.mode.isNone || (t .P).isSome) (bodyP tm)

section Dfs

variable {tm : MultiTapeTM k₂ Bool Q₂} {C : List (ACGate x.length)} {s₂ M root : ℕ}

/- The store between two steps of the evaluation. -/
private def dst (x : List Bool) (root : ℕ) (mode : Option Bool) (p : List Bool) :
    Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x :=
  st (ctl mode) { root := Computability.encodeNat root, P := p } 1

/- Cleaning up after a step. -/
private lemma exec_cleanup {r : EvCtl} {R b c p : List Bool}
    (h : EvS.Fits { root := R, b := b, c := c, P := p } B) :
    Exec x B (clearP .b ;; clearP .c ;; ctlP fun r _ _ => ctl r.mode :
        Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
      (st r { root := R, b := b, c := c, P := p } 1)
      (st (ctl r.mode) { root := R, P := p } 1) := by
  have e1 := exec_clearP (K := EvK k₁ k₂) (a := .b) ((st_fits (Q₁ := Q₁) (Q₂ := Q₂) (x := x)
    (p := 1) (r := r)).mpr h)
  simp only [set_b] at e1
  have e2 := exec_clearP (a := .c) e1.fits.2
  simp only [set_c] at e2
  exact .seq e1 (.seq e2 (exec_ctlP (st_fits.mp e2.fits.2)))

private lemma exec_varP {r : EvCtl} {R c p : List Bool} {i : ℕ} (hi : i < x.length)
    (h : EvS.Fits { root := R, b := (Computability.encodeNat i).reverse, c := c, P := p } B) :
    Exec x B (varP : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
      (st r { root := R, b := (Computability.encodeNat i).reverse, c := c, P := p } 1)
      (st { r with mode := some (x.getD i false) } { root := R, c := c, P := p } 1) := by
  have e1 := exec_moveAll (K := EvK k₁ k₂) (a := .b) (b := .a) (by simp)
    ((st_fits (Q₁ := Q₁) (Q₂ := Q₂) (x := x) (p := 1) (r := r)).mpr h)
    (by have := h.b; simpa only [st_b, st_a, List.length_nil, Nat.add_zero] using this)
  simp only [st_b, st_a, List.reverse_reverse, List.append_nil, set_a, set_b] at e1
  have hloop : ∀ m, m ≤ i → (st r { root := R, a := Computability.encodeNat m, c := c, P := p }
        ⟨1 + (i - m), by omega⟩ : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B →
      Exec x B (.loop (fun _ _ t => (t .a).isSome) (decP .a .tmp ;; moveP 1) :
          Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
        (st r { root := R, a := Computability.encodeNat m, c := c, P := p } ⟨1 + (i - m), by omega⟩)
        (st r { root := R, c := c, P := p } ⟨1 + i, by omega⟩) := by
    intro m
    induction m with
    | zero => exact fun _ h => .loopF h rfl
    | succ m ih =>
      intro hm h
      have hne : Computability.encodeNat (m + 1) ≠ [] := fun h => by simp [encodeNat_eq_nil] at h
      have f1 := exec_decP (a := .a) (t := .tmp) (by simp) h rfl
      simp only [st_a, decBits_encodeNat, set_a] at f1
      have f2 := exec_moveP (d := 1) f1.fits.2
      have hp : (moveInputPos (⟨1 + (i - (m + 1)), by omega⟩ : Fin (x.length + 2)) 1) =
          ⟨1 + (i - m), by omega⟩ := by
        refine Fin.ext ?_
        rw [val_move_pos, ite_eq_right (by simp; omega)]
        simp only
        omega
      simp only [st_pos, st_setPos, hp] at f2
      refine .loopT h ?_ (.seq f1 f2) (ih (by omega) f2.fits.2)
      simp only [Store.eval, st_a]
      cases hl : Computability.encodeNat (m + 1) with
      | nil => exact absurd hl hne
      | cons b l => rfl
  have e2 := hloop i le_rfl (by
    have := e1.fits.2
    simpa using this)
  have e3 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂) (x := x)
    (p := ⟨1 + i, by omega⟩) (r := r)
    (f := fun r i _ => { r with mode := some (i == some true) }) (st_fits.mp e2.fits.2)
  have hin : inputAt x (⟨1 + i, by omega⟩ : Fin (x.length + 2)) = some x[i] := by
    rw [inputAt_eq (i := i) (by simp; omega), List.getElem?_eq_getElem hi]
  rw [hin] at e3
  have e4 := exec_rewindP e3.fits.2
  refine .seq e1 (.seq (e2.congr ?_ rfl) (.seq e3 (e4.congr rfl ?_)))
  · congr 1
    simp
  · rw [List.getD, List.getElem?_eq_getElem hi]
    simp only [st_setPos, Option.getD_some]
    cases x[i] <;> rfl

/- The store after `gateP` when the gate has a given description. -/
private lemma gst_eq {mode : Option Bool} {ud : Bool} {p : List Bool} {kind : ℕ} {refs : List ℕ}
    (h : pr C (idx C root p) = (kind, refs)) :
    (gst C root mode false ud p [] : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) =
      st (dctl { ctl mode with ud := ud } kind refs)
        { root := Computability.encodeNat root, b := refStk refs 0, c := refStk refs 1, P := p }
        1 := by
  unfold gst
  rw [h]
  rfl

private lemma exec_body_down (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {p : List Bool} (hv : Valid C root p) (hp : p.length ≤ B)
    {m : Option Bool} {p' : List Bool}
    (h : (gst C root none false false p [] : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B →
      ∃ (r : EvCtl) (b c : List Bool), r.mode = m ∧ Exec x B downP
        (gst C root none false false p [] : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)
        (st r { root := Computability.encodeNat root, b := b, c := c, P := p' } 1)) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root none p)
      (dst x root m p') := by
  have e1 := exec_gateP (k₁ := k₁) (Q₁ := Q₁) (mode := none) (ud := false) hC htm hB hB' hv hp
  obtain ⟨r, b, c, rfl, e2⟩ := h e1.fits.2
  exact .seq (.iteF e1.fits.1 rfl (.seq e1 e2)) (exec_cleanup (st_fits.mp e2.fits.2))

private lemma exec_body_up (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {v d : Bool} {p : List Bool} (hv : Valid C root (d :: p))
    (hp : p.length + 1 ≤ B) {m : Option Bool} {p' : List Bool}
    (h : (gst C root (some v) false d p [] : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B →
      ∃ (r : EvCtl) (b c : List Bool), r.mode = m ∧ Exec x B upP
        (gst C root (some v) false d p [] : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x)
        (st r { root := Computability.encodeNat root, b := b, c := c, P := p' } 1)) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root (some v) (d :: p))
      (dst x root m p') := by
  have e1 := exec_gateP (k₁ := k₁) (Q₁ := Q₁) (mode := some v) (ud := d) hC htm hB hB' hv.1
    (by omega)
  have hF := st_fits.mp e1.fits.1
  have hF' : EvS.Fits { root := Computability.encodeNat root, P := d :: p } B :=
    { hF with P := by simpa using hp }
  have f1 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂) (x := x) (p := 1)
    (r := ctl (some v)) (f := fun r _ t => { r with ud := (t .P).getD false }) hF'
  have f2 := exec_popP (a := .P) f1.fits.2
  simp only [st_P, List.tail_cons, set_P] at f2
  obtain ⟨r, b, c, rfl, e2⟩ := h e1.fits.2
  exact .seq (.iteT f1.fits.1 rfl (.seq f1 (.seq f2 (.seq e1 e2))))
    (exec_cleanup (st_fits.mp e2.fits.2))

/- Evaluating an input gate. -/
private lemma exec_down_var (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {p : List Bool} (hv : Valid C root p) (hp : p.length ≤ B) {i : ℕ}
    (hi : i < x.length) (h : pr C (idx C root p) = (0, [i])) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root none p)
      (dst x root (some (x.getD i false)) p) := by
  refine exec_body_down hC htm hB hB' hv hp (fun hfit => ?_)
  rw [gst_eq h] at hfit ⊢
  exact ⟨_, _, _, rfl, .iteT hfit rfl (exec_varP hi (st_fits.mp hfit))⟩

/- Evaluating a constant gate. -/
private lemma exec_down_const (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {p : List Bool} (hv : Valid C root p) (hp : p.length ≤ B) {b : Bool}
    (h : pr C (idx C root p) = (1, [if b then 1 else 0])) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root none p)
      (dst x root (some b) p) := by
  have hb : b = ((refStk [if b then 1 else 0] 0).head?).isSome := by cases b <;> rfl
  conv => rhs; rw [hb]
  refine exec_body_down hC htm hB hB' hv hp (fun hfit => ?_)
  rw [gst_eq h] at hfit ⊢
  exact ⟨_, _, _, rfl, .iteF hfit rfl (.iteT hfit rfl (exec_ctlP (st_fits.mp hfit)))⟩

/- Going down to the first reference. -/
private lemma exec_down_ref (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {p : List Bool} (hv : Valid C root p) (hp : p.length + 1 ≤ B) {k a : ℕ}
    {l : List ℕ} (hk : 2 ≤ k) (hk' : k < 5) (h : pr C (idx C root p) = (k, a :: l)) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root none p)
      (dst x root none (false :: p)) := by
  refine exec_body_down hC htm hB hB' hv (by omega) (fun hfit => ?_)
  rw [gst_eq h] at hfit ⊢
  have hkind := kind_dctl { ctl none with ud := false } hk' (a :: l)
  have e1 := exec_pushP (K := EvK k₁ k₂) (a := .P) (f := fun _ _ _ => false) hfit
    (by simpa only [st_P] using hp)
  simp only [st_P, set_P] at e1
  refine ⟨_, _, _, rfl, .iteF hfit ?_ (.iteF hfit ?_ (.iteT hfit rfl e1))⟩
  · simp only [Store.eval, st_reg, hkind, decide_eq_false_iff_not]; omega
  · simp only [Store.eval, st_reg, hkind, decide_eq_false_iff_not]; omega

/- Evaluating a conjunction or a disjunction without references. -/
private lemma exec_down_empty (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {p : List Bool} (hv : Valid C root p) (hp : p.length ≤ B) {k : ℕ}
    (hk : 2 ≤ k) (hk' : k < 5) (h : pr C (idx C root p) = (k, [])) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root none p)
      (dst x root (some (decide (k = 3))) p) := by
  have hkind := kind_dctl { ctl none with ud := false } hk' []
  refine exec_body_down hC htm hB hB' hv hp (fun hfit => ?_)
  rw [gst_eq h] at hfit ⊢
  refine ⟨_, _, _, ?_, .iteF hfit ?_ (.iteF hfit ?_ (.iteF hfit rfl
    (exec_ctlP (st_fits.mp hfit))))⟩
  · simp only [hkind]
  · simp only [Store.eval, st_reg, hkind, decide_eq_false_iff_not]; omega
  · simp only [Store.eval, st_reg, hkind, decide_eq_false_iff_not]; omega

/- Going up to a negation. -/
private lemma exec_up_not (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {v d : Bool} {p : List Bool} (hv : Valid C root (d :: p))
    (hp : p.length + 1 ≤ B) {l : List ℕ} (h : pr C (idx C root p) = (2, l)) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root (some v) (d :: p))
      (dst x root (some !v) p) := by
  refine exec_body_up hC htm hB hB' hv hp (fun hfit => ?_)
  rw [gst_eq h] at hfit ⊢
  exact ⟨_, _, _, rfl, .iteT hfit rfl (exec_ctlP (st_fits.mp hfit))⟩

/- Going down to the second reference of a conjunction or a disjunction. -/
private lemma exec_up_second (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {p : List Bool} (hv : Valid C root (false :: p))
    (hp : p.length + 1 ≤ B) {k a b : ℕ} (hk : 3 ≤ k) (hk' : k < 5)
    (h : pr C (idx C root p) = (k, [a, b])) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂))
      (dst x root (some (decide (k = 3))) (false :: p)) (dst x root none (true :: p)) := by
  have hkind := kind_dctl { ctl (some (decide (k = 3))) with ud := false } hk' [a, b]
  refine exec_body_up hC htm hB hB' hv hp (fun hfit => ?_)
  rw [gst_eq h] at hfit ⊢
  have e1 := exec_pushP (K := EvK k₁ k₂) (a := .P) (f := fun _ _ _ => true) hfit
    (by simpa only [st_P] using hp)
  simp only [st_P, set_P] at e1
  refine ⟨_, _, _, rfl, .iteF hfit ?_ (.iteT hfit ?_ (.seq e1
    (exec_ctlP (st_fits.mp e1.fits.2))))⟩
  · simp only [Store.eval, st_reg, hkind, decide_eq_false_iff_not]; omega
  · simp only [Store.eval, st_reg, hkind]
    simp [dctl, ctl]

/- Going up to a conjunction or a disjunction whose value is known. -/
private lemma exec_up_done (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) {v d : Bool} {p : List Bool} (hv : Valid C root (d :: p))
    (hp : p.length + 1 ≤ B) {k : ℕ} {l : List ℕ} (hk : 3 ≤ k) (hk' : k < 5)
    (h : pr C (idx C root p) = (k, l))
    (hd : d = true ∨ l.length ≤ 1 ∨ v ≠ decide (k = 3)) :
    Exec x B (bodyP tm : Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (dst x root (some v) (d :: p))
      (dst x root (some v) p) := by
  have hkind := kind_dctl { ctl (some v) with ud := d } hk' l
  refine exec_body_up hC htm hB hB' hv hp (fun hfit => ?_)
  rw [gst_eq h] at hfit ⊢
  refine ⟨_, _, _, rfl, .iteF hfit ?_ (.iteF hfit ?_ (exec_skip hfit))⟩
  · simp only [Store.eval, st_reg, hkind, decide_eq_false_iff_not]; omega
  · simp only [Store.eval, st_reg, hkind]
    rcases hd with rfl | hl | hv
    · simp [dctl]
    · simp [dctl, hl]
    · simp [dctl, ctl, hv]

private lemma all_eq_foldr (f : ℕ → Bool) (l : List ℕ) : l.all f =
    l.foldr (fun r v => if f r = decide (3 = 3) then v else !decide (3 = 3)) (decide (3 = 3)) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.all_cons, List.foldr_cons, ih]
    cases f r <;> rfl

private lemma any_eq_foldr (f : ℕ → Bool) (l : List ℕ) : l.any f =
    l.foldr (fun r v => if f r = decide (4 = 3) then v else !decide (4 = 3)) (decide (4 = 3)) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.any_cons, List.foldr_cons, ih]
    cases f r <;> rfl

/- **Depth-first evaluation.** To evaluate the gate at the end of the path `p` it suffices to go
on from the store that holds its value; the path never gets longer than its length plus the depth
of the gate. -/
private lemma exec_dfs (hC : Good C M) (htm : Describes tm C s₂) (hB : 2 * s₂ + 1 ≤ B)
    (hB' : 4 * M + 9 ≤ B) (j : ℕ) : ∀ (p : List Bool), Valid C root p → idx C root p = j →
      p.length + gateDep C j ≤ B → ∀ T : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x,
        Exec x B (dfsP tm) (dst x root
          (some (gateVal C (fun i => x.getD (i : ℕ) false) j)) p) T →
        Exec x B (dfsP tm) (dst x root none p) T := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro p hv hj hp T h
    have hjC : j < C.length := hj ▸ hv.idx_lt hC
    have hroot : root < 2 ^ M := (Valid.of_append (q := p) (p := []) (by simpa using hv) :
      root < C.length).trans_le hC.length_le
    have hRs : root.size ≤ M := Nat.size_le.mpr hroot
    have hfit : ∀ (m : Option Bool) (q : List Bool), q.length ≤ B →
        (dst x root m q : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B := by
      intro m q hq
      refine st_fits.mpr ?_
      constructor <;> simp <;> omega
    have hpr := pr_eq hjC
    have hval := gateVal_eq hC.wf (fun i : Fin x.length => x.getD (i : ℕ) false) hjC
    have hfan := hC.fanIn _ (List.getElem_mem hjC)
    have hmf := hC.modFree _ (List.getElem_mem hjC)
    have hlt : ∀ r ∈ gateInputs C[j], r < j ∧ gateDep C r < gateDep C j := fun r hr =>
      ⟨hC.wf j hjC r hr, gateDep_lt hC.wf hjC hr⟩
    -- the two references of a conjunction or a disjunction
    have hgate : ∀ k l, 3 ≤ k → k < 5 → C[j] = (if k = 3 then .andGate l else .orGate l) →
        l.length ≤ 2 → pr C (idx C root p) = (k, l) →
        (∀ r ∈ l, r < j ∧ gateDep C r < gateDep C j) →
        (gateVal C (fun i => x.getD (i : ℕ) false) j =
          l.foldr (fun r v => if gateVal C (fun i => x.getD (i : ℕ) false) r = decide (k = 3)
            then v else !decide (k = 3)) (decide (k = 3))) →
        Exec x B (dfsP tm) (dst x root none p : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) T := by
      intro k l hk hk' _ hl hpr hlt hval
      match l, hl with
      | [], _ =>
        refine .loopT (hfit _ _ (by omega)) rfl (exec_down_empty hC htm hB hB' hv (by omega)
          (by omega) hk' hpr) ?_
        rw [hval] at h
        exact h
      | [a], _ =>
        obtain ⟨ha, hda⟩ := hlt a (by simp)
        have hv' : Valid C root (false :: p) := ⟨hv, by rw [hpr]; simp only; omega, by
          rw [hpr]; simp⟩
        have hidx : idx C root (false :: p) = a := by rw [idx, hpr]; rfl
        refine .loopT (hfit _ _ (by omega)) rfl (exec_down_ref hC htm hB hB' hv (by omega)
          (by omega) hk' hpr) (ih a ha _ hv' hidx (by simp; omega) T ?_)
        refine .loopT (hfit _ _ (by simp; omega)) rfl (exec_up_done hC htm hB hB' hv' (by omega) hk
          hk' hpr (.inr (.inl (by simp)))) ?_
        have hv2 : gateVal C (fun i => x.getD (i : ℕ) false) j =
            gateVal C (fun i => x.getD (i : ℕ) false) a := by
          rw [hval, List.foldr_cons, List.foldr_nil]
          generalize gateVal C (fun i => x.getD (i : ℕ) false) a = u
          cases u <;> cases decide (k = 3) <;> rfl
        rw [hv2] at h
        exact h
      | [a, b], _ =>
        obtain ⟨ha, hda⟩ := hlt a (by simp)
        obtain ⟨hb, hdb⟩ := hlt b (by simp)
        have hv' : Valid C root (false :: p) := ⟨hv, by rw [hpr]; simp only; omega, by
          rw [hpr]; simp⟩
        have hv'' : Valid C root (true :: p) := ⟨hv, by rw [hpr]; simp only; omega, by
          rw [hpr]; simp⟩
        have hidx : idx C root (false :: p) = a := by rw [idx, hpr]; rfl
        have hidx' : idx C root (true :: p) = b := by rw [idx, hpr]; rfl
        refine .loopT (hfit _ _ (by omega)) rfl (exec_down_ref hC htm hB hB' hv (by omega)
          (by omega) hk' hpr) (ih a ha _ hv' hidx (by simp; omega) T ?_)
        by_cases hva : gateVal C (fun i => x.getD (i : ℕ) false) a = decide (k = 3)
        · rw [hva]
          refine .loopT (hfit _ _ (by simp; omega)) rfl (exec_up_second hC htm hB hB' hv'
            (by omega) hk hk' hpr) (ih b hb _ hv'' hidx' (by simp; omega) T ?_)
          refine .loopT (hfit _ _ (by simp; omega)) rfl (exec_up_done hC htm hB hB' hv'' (by omega)
            hk hk' hpr (.inl rfl)) ?_
          have hv2 : gateVal C (fun i => x.getD (i : ℕ) false) j =
              gateVal C (fun i => x.getD (i : ℕ) false) b := by
            rw [hval, List.foldr_cons, List.foldr_cons, List.foldr_nil, ite_eq_left hva]
            generalize gateVal C (fun i => x.getD (i : ℕ) false) b = u
            cases u <;> cases decide (k = 3) <;> rfl
          rw [hv2] at h
          exact h
        · refine .loopT (hfit _ _ (by simp; omega)) rfl (exec_up_done hC htm hB hB' hv' (by omega)
            hk hk' hpr (.inr (.inr hva))) ?_
          have hv2 : gateVal C (fun i => x.getD (i : ℕ) false) j =
              gateVal C (fun i => x.getD (i : ℕ) false) a := by
            rw [hval, List.foldr_cons, ite_eq_right hva]
            revert hva
            generalize gateVal C (fun i => x.getD (i : ℕ) false) a = u
            cases u <;> cases decide (k = 3) <;> simp
          rw [hv2] at h
          exact h
    cases hg : C[j] with
    | var i =>
      rw [hg] at hval hpr
      refine .loopT (hfit _ _ (by omega)) rfl
        (exec_down_var hC htm hB hB' hv (by omega) i.isLt (by rw [hj, hpr]; rfl)) ?_
      rw [hval] at h
      exact h
    | const b =>
      rw [hg] at hval hpr
      refine .loopT (hfit _ _ (by omega)) rfl
        (exec_down_const hC htm hB hB' hv (by omega) (b := b) (by rw [hj, hpr]; rfl)) ?_
      rw [hval] at h
      exact h
    | notGate a =>
      rw [hg] at hval hpr hlt
      obtain ⟨ha, hda⟩ := hlt a (by simp [gateInputs])
      have hpr' : pr C (idx C root p) = (2, [a]) := by rw [hj, hpr]; rfl
      have hv' : Valid C root (false :: p) := ⟨hv, by rw [hpr'], by rw [hpr']; simp⟩
      have hidx : idx C root (false :: p) = a := by rw [idx, hpr']; rfl
      refine .loopT (hfit _ _ (by omega)) rfl (exec_down_ref hC htm hB hB' hv (by omega)
        le_rfl (by omega) hpr') (ih a ha _ hv' hidx (by simp; omega) T ?_)
      refine .loopT (hfit _ _ (by simp; omega)) rfl (exec_up_not hC htm hB hB' hv' (by omega)
        hpr') ?_
      rw [hval] at h
      exact h
    | andGate l =>
      rw [hg] at hval hpr hlt hfan
      refine hgate 3 l le_rfl (by omega) hg hfan (by rw [hj, hpr]; rfl) hlt ?_
      rw [hval, gateValue]
      exact all_eq_foldr _ l
    | orGate l =>
      rw [hg] at hval hpr hlt hfan
      refine hgate 4 l (by omega) (by omega) hg hfan (by rw [hj, hpr]; rfl) hlt ?_
      rw [hval, gateValue]
      exact any_eq_foldr _ l
    | modGate m l => rw [hg] at hmf; exact hmf.elim

end Dfs

/-! ### The evaluator -/

/- The program evaluating the circuit: it computes the number of gates, evaluates the last gate
and writes its value; a circuit without gates has the value `false`. -/
private noncomputable def evalP (tm₁ : MultiTapeTM k₁ Bool Q₁) (tm₂ : MultiTapeTM k₂ Bool Q₂) :
    Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) :=
  run₁ tm₁ ;; normP .cap ;;
    .ite (fun _ _ t => (t .cap).isSome) (moveAll .cap .root ;; decP .root .tmp ;; dfsP tm₂)
      (ctlP fun r _ _ => { r with mode := some false }) ;;
    .act fun r _ _ => ⟨r, fun _ => .keep, 0, r.2.2.mode⟩

private lemma exec_evalP {tm₁ : MultiTapeTM k₁ Bool Q₁} {tm₂ : MultiTapeTM k₂ Bool Q₂}
    {C : List (ACGate x.length)} {M s₁ s₂ : ℕ} (hC : Good C M) (htm : Describes tm₂ C s₂)
    {w : List Bool} (h₁ : tm₁.Computes (List.replicate x.length true) w)
    (hw : Computability.decodeNat w = C.length)
    (hs₁ : tm₁.RunsInSpace (List.replicate x.length true) s₁) (hB₁ : 2 * s₁ + 1 ≤ B)
    (hB₂ : 2 * s₂ + 1 ≤ B) (hBM : 4 * M + 9 ≤ B) (hBD : circuitDepth C ≤ B) :
    ∃ T : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x,
      Exec x B (evalP tm₁ tm₂) (Store.init (idle k₁ Q₁, idle k₂ Q₂, ctl none)) T ∧
      T.out = [decide ((circuitEval C fun i => x.getD (i : ℕ) false).getLast? = some true)] := by
  have hnorm : (normBits w) = Computability.encodeNat C.length := by
    rw [← encodeNat_decodeNat, hw]
  have hCl : (Computability.encodeNat C.length).length ≤ M + 1 :=
    length_encodeNat_le_iff.mpr (hC.length_le.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hwl : w.length ≤ M + 1 := by
    refine le_trans ?_ hCl
    rw [← hnorm]
    unfold normBits
    split_ifs <;> simp
  have hF : EvS.Fits {} B := by constructor <;> simp
  have e1 := exec_run₁ (k₂ := k₂) (Q₂ := Q₂) h₁ hs₁ hB₁ (r := ctl none) hF rfl (by omega)
  have e2 := exec_normP (a := .cap) e1.fits.2 (w := w) rfl (by omega)
  simp only [set_cap, hnorm] at e2
  -- the last action
  have hlast : ∀ (v : Bool) (s : EvS), s.Fits B → Exec x B
      (.act fun r _ _ => ⟨r, fun _ => .keep, 0, r.2.2.mode⟩ :
        Prog (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂)) (st (ctl (some v)) s 1)
      { (st (ctl (some v)) s 1 : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) with out := [v] } := by
    intro v s hs
    have hf : (st (ctl (some v)) s 1 : Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B :=
      st_fits.mpr hs
    exact exec_act hf (fun k => hf k)
      (Store.ext rfl rfl (moveInputPos_zero (1 : Fin (x.length + 2))) rfl)
  have hinit : (Store.init (idle k₁ Q₁, idle k₂ Q₂, ctl none) :
      Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x) = st (ctl none) {} 1 :=
    Store.ext rfl (funext fun k => by cases k <;> rfl) rfl rfl
  rw [hinit]
  by_cases hC0 : C = []
  · subst hC0
    have e3 := exec_ctlP (k₁ := k₁) (Q₁ := Q₁) (k₂ := k₂) (Q₂ := Q₂) (x := x) (p := 1)
      (r := ctl none) (f := fun r _ _ => { r with mode := some false }) (st_fits.mp e2.fits.2)
    exact ⟨_, .seq e1 (.seq e2 (.seq (.iteF e2.fits.2 rfl e3)
      (hlast false _ (st_fits.mp e2.fits.2)))), rfl⟩
  · have hpos : 0 < C.length := List.length_pos_of_ne_nil hC0
    obtain ⟨root, hroot⟩ : ∃ root, C.length = root + 1 := ⟨C.length - 1, by omega⟩
    have hne : Computability.encodeNat C.length ≠ [] := fun h => by
      rw [encodeNat_eq_nil] at h
      omega
    have e3 := exec_moveAll (K := EvK k₁ k₂) (a := .cap) (b := .root) (by simp) e2.fits.2
      (by simp only [st_cap, st_root, List.length_reverse, List.length_nil]; omega)
    simp only [st_cap, st_root, List.reverse_reverse, List.append_nil, set_root, set_cap] at e3
    have e4 := exec_decP (a := .root) (t := .tmp) (by simp) e3.fits.2 rfl
    simp only [st_root, set_root, hroot, decBits_encodeNat] at e4
    set a : Fin x.length → Bool := fun i => x.getD (i : ℕ) false with ha
    have hv : Valid C root [] := by
      change root < C.length
      omega
    have hval : ∀ v : Bool, (dst x root (some v) [] :
        Store (EvK k₁ k₂) (EvReg k₁ k₂ Q₁ Q₂) x).Fits B := by
      intro v
      have h := st_fits.mp e4.fits.2
      exact st_fits.mpr { h with P := by simp, cap := by simp }
    have e5 := exec_dfs (k₁ := k₁) (Q₁ := Q₁) hC htm hB₂ hBM root [] hv rfl
      (by have := gateDep_le_circuitDepth C root; simp; omega)
      (dst x root (some (gateVal C a root)) []) (.loopF (hval _) rfl)
    refine ⟨_, .seq e1 (.seq e2 (.seq (.iteT e2.fits.2 ?_ (.seq e3 (.seq (e4.congr ?_ rfl) e5)))
      (hlast (gateVal C a root) _ (st_fits.mp (hval true))))), ?_⟩
    · simp only [Store.eval, st_cap]
      cases hl : (Computability.encodeNat C.length).reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hl) hne
      | cons b l => rfl
    · rw [hroot]
    · rw [getLast?_circuitEval a hC0, hroot, Nat.add_sub_cancel]
      simp

/-- **A machine evaluating a uniform circuit.** For two machines `tm₁` and `tm₂` with finitely many
states there are a constant `c` and one machine `tm` with finitely many states that evaluates
circuits as follows. Let `x` be an input word of length `n` and `C` a flat Boolean circuit with `n`
inputs that is well formed, without `mod` gates and of fan-in at most two, with at most `2 ^ M`
gates, `n ≤ 2 ^ M` and `M ≥ 1` (`Good`), and of depth at most `D`. If `tm₁` computes from `1^n`, in
space `s₁`, a word that decodes to the number of gates of `C`, and `tm₂` describes the gates of `C`
in space `s₂` (`Describes`), then `tm` computes on `x` the word `[true]` if the last gate of `C` has
the value `true` on `x`, and the word `[false]` otherwise, in space `c * (M + s₁ + s₂ + D + 1)`. -/
public theorem exists_evaluator [Finite Q₁] [Finite Q₂] (tm₁ : MultiTapeTM k₁ Bool Q₁)
    (tm₂ : MultiTapeTM k₂ Bool Q₂) :
    ∃ (c k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      ∀ (x : List Bool) (C : List (ACGate x.length)) (M s₁ s₂ D : ℕ), Good C M →
        Describes tm₂ C s₂ →
        (∃ w, tm₁.Computes (List.replicate x.length true) w ∧
          Computability.decodeNat w = C.length) →
        tm₁.RunsInSpace (List.replicate x.length true) s₁ → circuitDepth C ≤ D →
        tm.Computes x
          [decide ((circuitEval C fun i => x.getD (i : ℕ) false).getLast? = some true)] ∧
        tm.RunsInSpace x (c * (M + s₁ + s₂ + D + 1)) := by
  obtain ⟨k, State, hfin, tm, h⟩ := exists_machine (evalP tm₁ tm₂)
    (idle k₁ Q₁, idle k₂ Q₂, ctl none)
  refine ⟨Fintype.card (EvK k₁ k₂) * 11, k, State, hfin, tm,
    fun x C M s₁ s₂ D hC htm ⟨w, hw₁, hw₂⟩ hs₁ hD => ?_⟩
  obtain ⟨T, hT, hout⟩ := exec_evalP (B := 4 * M + 2 * s₁ + 2 * s₂ + D + 10) hC htm hw₁ hw₂ hs₁
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := h x _ T hT
  rw [hout] at h1
  refine ⟨h1, h2.mono ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Cslib.Complexity.CircuitEvaluator
