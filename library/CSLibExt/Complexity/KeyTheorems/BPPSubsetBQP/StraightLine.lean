/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.BasisGates
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Uniform compilation of straight-line NAND programs

A gate reads two absolute wire addresses; its position determines its fresh output wire.
The emitter preserves wire values and uses at most six two-local gates per instruction.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt MetaMathlibExt.ComplexityTheory

namespace Nand
variable {α : Type} [BitstringEncoding α]

/-- Choosing between two polynomial-time descriptions using a polynomial-time Boolean test is
polynomial-time. -/
theorem conditional {P : α → Prop} [DecidablePred P] {β : Type} [BitstringEncoding β]
    {f g : α → β} (hp : PolyRaw (fun x => decide (P x))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => if P x then f x else g x) :=
  (PolyRaw.ite hp hf hg).congr fun x => by simp

/-- The encoding of a fixed controlled gate is polynomial-time in its two wire addresses. -/
theorem controlled_raw (U : Matrix (Fin 2) (Fin 2) GRat) {a b : α → ℕ}
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => controlledGate U (a x) (b x)) := by
  unfold controlledGate
  exact conditional ((PolyRaw.pair ha hb).comp PolyRaw.natLt)
    (ha.pair (hb.pair (PolyRaw.const _))) (hb.pair (ha.pair (PolyRaw.const _)))

/-- The encoding of a fixed gate with a spectator is polynomial-time in its two wire addresses. -/
theorem embedded_raw (U : Matrix (Fin 2) (Fin 2) GRat) {a b : α → ℕ}
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => embeddedGate U (a x) (b x)) := by
  unfold embeddedGate
  exact conditional ((PolyRaw.pair ha hb).comp PolyRaw.natLt)
    (ha.pair (hb.pair (PolyRaw.const _))) (hb.pair (ha.pair (PolyRaw.const _)))

/-- The rational-gate list for one NAND is polynomial-time in its operand and destination
addresses. -/
theorem nandBlock_raw {a b t : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) (ht : PolyRaw t) :
    PolyRaw (fun x => nandBlock (a x) (b x) (t x)) := by
  unfold nandBlock toffoliGates
  apply PolyRaw.append _ (PolyRaw.singleton (embedded_raw _ ht ha))
  apply conditional ((ha.pair hb).comp PolyRaw.natEq) (PolyRaw.singleton (controlled_raw _ ha ht))
  exact PolyRaw.cons (controlled_raw _ hb ht) (PolyRaw.cons (controlled_raw _ ha hb)
    (PolyRaw.cons (controlled_raw _ hb ht) (PolyRaw.cons (controlled_raw _ ha hb)
      (PolyRaw.singleton (controlled_raw _ ha ht)))))

/-- Compile source-address pairs in sequence, allocating consecutive fresh targets. -/
def emit (n : ℕ) (ps : List (ℕ × ℕ)) : List QGate :=
  ps.zipIdx.flatMap fun z => nandBlock z.1.1 z.1.2 (n + z.2)

/-- Indexed concatenation of the NAND blocks is polynomial-time whenever the initial target
address and list of operands are polynomial-time. -/
theorem emit_raw {n : α → ℕ} {ps : α → List (ℕ × ℕ)} (hn : PolyRaw n) (hp : PolyRaw ps) :
    PolyRaw (fun x => emit (n x) (ps x)) := by
  let f (x : α) (z : (ℕ × ℕ) × ℕ) := nandBlock z.1.1 z.1.2 (n x + z.2)
  apply PolyRaw.listFlatMapIdx (f := f) hp
  exact nandBlock_raw (PolyRaw.snd_fst.comp PolyRaw.fst) (PolyRaw.snd_fst.comp PolyRaw.snd)
    ((PolyRaw.fst.comp hn).natAdd PolyRaw.snd_snd)

end Nand

end

section

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes

namespace Nand

/-- A fixed local update formula over named input pins and binary NAND. -/
inductive Formula (ι : Type) where
  | pin : ι → Formula ι
  | nand : Formula ι → Formula ι → Formula ι

namespace Formula
variable {ι : Type}

/-- Evaluate the formula in a Boolean valuation of its pins. -/
def eval (v : ι → Bool) : Formula ι → Bool
  | .pin i => v i
  | .nand a b => !(eval v a && eval v b)

/-- Number of fresh wires used by the formula translation, including its output wire. -/
def size : Formula ι → ℕ
  | .pin _ => 2
  | .nand a b => a.size + b.size + 1

/-- Emit the formula in postorder, with its result always on the last allocated wire. -/
def program (ports : ι → ℕ) (start : ℕ) : Formula ι → List (ℕ × ℕ)
  | .pin i => [(ports i, ports i), (start, start)]
  | .nand a b => program ports start a ++ program ports (start + a.size) b ++
      [(start + a.size - 1, start + a.size + b.size - 1)]

/-- Every compiled formula allocates a nonempty block, even if it only copies a pin. -/
theorem size_pos (f : Formula ι) : 0 < f.size := by cases f <;> simp [size]

/-- The instruction count of a compiled formula equals its syntactic wire budget. -/
@[simp] theorem length_program (f : Formula ι) (ports : ι → ℕ) (start : ℕ) :
    (program ports start f).length = f.size := by
  induction f generalizing start <;> simp [program, size, Nat.add_assoc, *]

variable {α : Type} [BitstringEncoding α]

/-- A fixed formula has a polynomial-time emitter when each input address and the starting address
are polynomial-time. -/
theorem polyRaw_program (f : Formula ι) (ports : ι → α → ℕ) (hp : ∀ i, PolyRaw (ports i))
    (start : α → ℕ) (hs : PolyRaw start) : PolyRaw (fun x => program (fun i =>
        ports i x) (start x) f) := by
  induction f generalizing start with
  | pin i => exact (hp i |>.pair (hp i)).cons (hs.pair hs |>.singleton)
  | nand a b ha hb =>
    have h₁ := hs.natAdd (PolyRaw.const a.size)
    have h₂ := h₁.natAdd (PolyRaw.const b.size)
    exact ((ha start hs).append (hb _ h₁)).append
      (((h₁.natSub (PolyRaw.const 1)).pair (h₂.natSub (PolyRaw.const 1))).singleton)

end Formula

/-- Execute the address-pair program in a Boolean wire store. -/
def evalTape (start : ℕ) : List (ℕ × ℕ) → (ℕ → Bool) → (ℕ → Bool)
  | [], v => v
  | (a, b) :: l, v => evalTape (start + 1) l (Function.update v start (!(v a && v b)))

/-- Each operand must refer to a wire preceding its destination. -/
def Valid (start : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (a, b) :: l => a < start ∧ b < start ∧ Valid (start + 1) l

/-- A concatenation is well-formed exactly when each part is well-formed at its own starting
address. -/
theorem valid_append {start : ℕ} {l r : List (ℕ × ℕ)} :
    Valid start (l ++ r) ↔ Valid start l ∧ Valid (start + l.length) r := by
  induction l generalizing start with
  | nil => simp [Valid]
  | cons x l ih => simp only [List.cons_append, Valid, ih, List.length_cons]; grind

/-- Evaluation of concatenated instruction lists composes their wire-store transformations. -/
theorem eval_append (start : ℕ) (l r : List (ℕ × ℕ)) (v : ℕ → Bool) :
    evalTape start (l ++ r) v = evalTape (start + l.length) r (evalTape start l v) := by
  induction l generalizing start v with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, evalTape, ih, List.length_cons]; congr 1; omega

/-- Evaluating a NAND program preserves all wires outside its interval of fresh targets. -/
theorem eval_keeps (start : ℕ) (l : List (ℕ × ℕ)) (v : ℕ → Bool) (j : ℕ)
    (hj : j < start ∨ start + l.length ≤ j) : evalTape start l v j = v j := by
  induction l generalizing start v with
  | nil => rfl
  | cons x l ih =>
    simp only [List.length_cons] at hj
    rw [evalTape, ih (start + 1) _ (by omega), Function.update_of_ne (by omega)]

/-- If each pin precedes the formula, compilation respects wire order and the last allocated wire
holds the formula's Boolean value. -/
theorem Formula.correct {ι : Type} (f : Formula ι) (ports : ι → ℕ) (start : ℕ)
    (hp : ∀ i, ports i < start) (v : ℕ → Bool) :
    Valid start (f.program ports start) ∧
    evalTape start (f.program ports start) v (start + f.size - 1) = f.eval (v ∘ ports) := by
  induction f generalizing start v with
  | pin i =>
    simp only [Formula.program, Formula.size, Formula.eval, Valid, evalTape]
    simp [hp, show start + 2 - 1 = start + 1 by omega]
  | nand a b ha hb =>
    obtain ⟨va, ea⟩ := ha start hp v
    let w := evalTape start (a.program ports start) v
    obtain ⟨vb, eb⟩ := hb (start + a.size) (fun i => (hp i).trans_le (Nat.le_add_right ..)) w
    have hw : w ∘ ports = v ∘ ports := funext fun i => eval_keeps _ _ _ _ (Or.inl (hp i))
    have hab := a.size_pos
    have hbb := b.size_pos
    simp only [Formula.program, Formula.size, valid_append, eval_append, List.length_append,
      Formula.length_program, evalTape, Valid, Formula.eval]
    have e₁ := eval_keeps (start + a.size) (b.program ports (start + a.size)) w (start + a.size - 1)
      (Or.inl (by omega))
    change w (start + a.size - 1) = _ at ea
    rw [hw] at eb
    constructor
    · exact ⟨⟨va, vb⟩, by omega, by omega, trivial⟩
    · simp only [show start + (a.size + b.size + 1) - 1 = start + (a.size + b.size) by omega,
        Function.update_self]
      change (!(evalTape _ _ w _ && evalTape _ _ w _)) = _
      rw [e₁, ea, eb]

/-- The emitter expands the first instruction at the current target and advances the target for
the suffix. -/
theorem emit_succ (start : ℕ) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    emit start (x :: l) = nandBlock x.1 x.2 start ++ emit (start + 1) l := by
  simp only [emit, List.zipIdx_cons, List.flatMap_cons, Nat.add_zero]
  rw [show l.zipIdx 1 = (l.zipIdx).map (fun z => (z.1, z.2 + 1)) by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
      omega]
  simp [List.flatMap_map, Nat.add_assoc, Nat.add_comm 1]

/-- A valid NAND tape becomes a well-formed quantum circuit of at most six gates per instruction,
computing the same complete wire store on clean targets. -/
theorem emit_correct (start N : ℕ) (l : List (ℕ × ℕ)) (v : Valid start l) (hw :
    start + l.length ≤ N) :
    (emit start l).length ≤ 6 * l.length ∧ (∀ g ∈ emit start l, QGateWellFormed N g) ∧
    ∀ s : Fin (2 ^ N), (∀ j, start ≤ j → j < start + l.length → readBit j s = false) →
      ∃ u, applyCircuit N (emit start l) (Pi.single s 1) = Pi.single u 1 ∧
        ∀ j, readBit j u = evalTape start l (fun j => readBit j s) j := by
  induction l generalizing start with
  | nil => exact ⟨le_rfl, by simp [emit], fun s _ => ⟨s, rfl, fun _ => rfl⟩⟩
  | cons ab l ih =>
    obtain ⟨ha, hb, hv⟩ := v
    simp only [List.length_cons] at hw ⊢
    have ht : start < N := by omega
    obtain ⟨hc, hg⟩ := nandBlock_budget ha hb ht
    obtain ⟨hl, hgs, ih⟩ := ih (start + 1) hv (by omega)
    rw [emit_succ, List.length_append]
    refine ⟨by omega, fun g h => (List.mem_append.mp h).elim (hg g) (hgs g), ?_⟩
    intro s hz
    let z := writeNand N ab.1 ab.2 start s
    have hs (i : ℕ) : readBit i z = Function.update (fun j => readBit j s) start
        (!(readBit ab.1 s && readBit ab.2 s)) i := by
      by_cases he : i = start
      · subst i; rw [Function.update_self]; exact read_write_new ht s (hz _ le_rfl (by omega))
      · rw [Function.update_of_ne he]; exact read_write_other he _
    obtain ⟨u, he, hr⟩ := ih z fun j hj hj' => by
      rw [hs, Function.update_of_ne (by omega)]
      exact hz _ (by omega) (by omega)
    refine ⟨u, ?_, fun j => ?_⟩
    · rw [applyCircuit_append, nandBlock_single ha hb ht, ← he]
    · rw [hr, evalTape, funext hs]

end Nand

end

section

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt
namespace Compiler
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- Specialize a map at a bounded natural argument; the table is finite for a fixed machine. -/
theorem polyChoice (n : ℕ) {i : α → ℕ} (hi : PolyRaw i) (f : ℕ → α → β)
    (hf : ∀ j < n, PolyRaw (f j)) {d : α → β} (hd : PolyRaw d) :
    PolyRaw (fun x => if i x < n then f (i x) x else d x) := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    refine (Nand.conditional (P :=
        fun x => i x = n) ((hi.pair (PolyRaw.const n)).comp PolyRaw.natEq)
      (hf n (by omega)) (ih (fun j hj => hf j (by omega)))).congr fun x => ?_
    by_cases e : i x = n
    · simp [e]
    · by_cases lt : i x < n
      · simp [e, lt, Nat.lt_succ_of_lt lt]
      · simp [e, lt, show ¬ i x < n + 1 by omega]

/-- A bounded index can select one of finitely many polynomial-time maps without a default case.
-/
theorem polyChoiceOfLt (n : ℕ) [Inhabited β] {i : α → ℕ} (hi : PolyRaw i) (hn : ∀ x, i x < n)
    (f : ℕ → α → β) (hf : ∀ j < n, PolyRaw (f j)) : PolyRaw (fun x => f (i x) x) :=
  (polyChoice n hi f hf (PolyRaw.const default)).congr fun x => by simp [hn]

/-- Binary remainder is polynomial-time by division, multiplication and truncated subtraction. -/
theorem polyMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x % g x) :=
  (hf.natSub (hg.natMul (hf.natDiv hg))).congr fun x => by
    have := Nat.mod_add_div (f x) (g x)
    omega

end Compiler

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
