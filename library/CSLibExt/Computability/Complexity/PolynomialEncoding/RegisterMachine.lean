/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledFun
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Register machines with eight bit-string registers

A register machine step recomputes each of eight bit-string registers from the old ones by an
expression (`E`): a register, a constant, `tail`, the first bit, concatenation, emptiness, a
conditional, a function of three bits, or a call of a raw implementation. Every such step has
a raw implementation. Running for the initial encoded length plus one steps is polynomial-time
if a measure `M` increases by at most `c` per step and the encoded length `L` satisfies
`M ≤ L ≤ K * M + K'` for fixed constants.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

open MetaMathlibExt ComplexityTheory BitstringEncoding

/-- Eight registers holding bit strings.

Source: derived here. -/
structure R8 where
  /-- Register 0. -/
  a0 : List Bool
  /-- Register 1. -/
  a1 : List Bool
  /-- Register 2. -/
  a2 : List Bool
  /-- Register 3. -/
  a3 : List Bool
  /-- Register 4. -/
  a4 : List Bool
  /-- Register 5. -/
  a5 : List Bool
  /-- Register 6. -/
  a6 : List Bool
  /-- Register 7. -/
  a7 : List Bool

/-- The registers as a nested pair, the form on which the encoding of a state is defined.

Source: derived here. -/
abbrev R8.T := List Bool × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool ×
  List Bool

/-- A state as a nested pair.

Source: derived here. -/
def R8.toT (s : R8) : R8.T := (s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7)

/-- A state from a nested pair.

Source: derived here. -/
def R8.ofT (t : R8.T) : R8 :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩

theorem R8.ofT_toT (s : R8) : R8.ofT s.toT = s := rfl
theorem R8.toT_ofT (t : R8.T) : (R8.ofT t).toT = t := rfl

instance : BitstringEncoding R8 :=
  ⟨{ encode := fun s => bitEncode s.toT
     decode := fun l => (bitDecode (α := R8.T) l).map R8.ofT
     decode_encode := fun s => by simp [R8.ofT_toT] }⟩

theorem R8.bitEncode_eq (s : R8) : bitEncode s = bitEncode s.toT := rfl

theorem R8.rep_toT : Rep R8.toT :=
  ⟨_root_.id, isPolyTime_id, fun s => by simp [R8.bitEncode_eq]⟩

theorem R8.rep_ofT : Rep R8.ofT :=
  ⟨_root_.id, isPolyTime_id, fun t => by simp [R8.bitEncode_eq, R8.toT_ofT]⟩

/-- Register access by index; out-of-range indices read the empty string.

Source: derived here. -/
def R8.get (i : ℕ) (s : R8) : List Bool :=
  match i with
  | 0 => s.a0 | 1 => s.a1 | 2 => s.a2 | 3 => s.a3
  | 4 => s.a4 | 5 => s.a5 | 6 => s.a6 | 7 => s.a7
  | _ => []

theorem R8.rep_get (i : ℕ) : Rep (R8.get i) := by
  have h1 : Rep (fun t : R8.T => t.2) := Rep.snd
  have h2 : Rep (fun t : R8.T => t.2.2) :=
    Rep.comp (f := fun t : R8.T => t.2) (g := Prod.snd) h1 Rep.snd
  have h3 : Rep (fun t : R8.T => t.2.2.2) :=
    Rep.comp (f := fun t : R8.T => t.2.2) (g := Prod.snd) h2 Rep.snd
  have h4 : Rep (fun t : R8.T => t.2.2.2.2) :=
    Rep.comp (f := fun t : R8.T => t.2.2.2) (g := Prod.snd) h3 Rep.snd
  have h5 : Rep (fun t : R8.T => t.2.2.2.2.2) :=
    Rep.comp (f := fun t : R8.T => t.2.2.2.2) (g := Prod.snd) h4 Rep.snd
  have h6 : Rep (fun t : R8.T => t.2.2.2.2.2.2) :=
    Rep.comp (f := fun t : R8.T => t.2.2.2.2.2) (g := Prod.snd) h5 Rep.snd
  have h7 : Rep (fun t : R8.T => t.2.2.2.2.2.2.2) :=
    Rep.comp (f := fun t : R8.T => t.2.2.2.2.2.2) (g := Prod.snd) h6 Rep.snd
  have key : ∀ {g : R8.T → List Bool} (_ : Rep g), Rep (fun s : R8 => g s.toT) :=
    fun hg => Rep.comp (f := R8.toT) (g := _) R8.rep_toT hg
  match i with
  | 0 => exact key Rep.fst
  | 1 => exact key (Rep.comp (f := fun t : R8.T => t.2) (g := Prod.fst) h1 Rep.fst)
  | 2 => exact key (Rep.comp (f := fun t : R8.T => t.2.2) (g := Prod.fst) h2 Rep.fst)
  | 3 => exact key (Rep.comp (f := fun t : R8.T => t.2.2.2) (g := Prod.fst) h3 Rep.fst)
  | 4 => exact key (Rep.comp (f := fun t : R8.T => t.2.2.2.2) (g := Prod.fst) h4 Rep.fst)
  | 5 => exact key (Rep.comp (f := fun t : R8.T => t.2.2.2.2.2) (g := Prod.fst) h5 Rep.fst)
  | 6 => exact key (Rep.comp (f := fun t : R8.T => t.2.2.2.2.2.2) (g := Prod.fst) h6 Rep.fst)
  | 7 => exact key h7
  | _ + 8 => exact Rep.const []

theorem R8.rep_mk {α : Type} [BitstringEncoding α] {g0 g1 g2 g3 g4 g5 g6 g7 : α → List Bool}
    (h0 : Rep g0) (h1 : Rep g1) (h2 : Rep g2) (h3 : Rep g3) (h4 : Rep g4) (h5 : Rep g5)
    (h6 : Rep g6) (h7 : Rep g7) :
    Rep (fun a => (⟨g0 a, g1 a, g2 a, g3 a, g4 a, g5 a, g6 a, g7 a⟩ : R8)) :=
  Rep.comp (f := fun a => (g0 a, g1 a, g2 a, g3 a, g4 a, g5 a, g6 a, g7 a)) (g := R8.ofT)
    (Rep.pair h0 (Rep.pair h1 (Rep.pair h2 (Rep.pair h3 (Rep.pair h4 (Rep.pair h5
      (Rep.pair h6 h7))))))) R8.rep_ofT

theorem R8.length_enc (s : R8) :
    (bitEncode s).length =
      2 * (bitEncode s.a0).length + 1 + (2 * (bitEncode s.a1).length + 1 +
      (2 * (bitEncode s.a2).length + 1 + (2 * (bitEncode s.a3).length + 1 +
      (2 * (bitEncode s.a4).length + 1 + (2 * (bitEncode s.a5).length + 1 +
      (2 * (bitEncode s.a6).length + 1 + (bitEncode s.a7).length)))))) := by
  simp [R8.bitEncode_eq, R8.toT, bitEncode_pair]

theorem R8.length_enc_eq (s : R8) :
    (bitEncode s).length = 6 * (s.a0.length + s.a1.length + s.a2.length + s.a3.length +
      s.a4.length + s.a5.length + s.a6.length) + 3 * s.a7.length + 7 := by
  rw [R8.length_enc]
  simp only [length_bitEncode_listBool]
  omega

/-- Total length of the registers.

Source: derived here. -/
def R8.tot (s : R8) : ℕ :=
  s.a0.length + s.a1.length + s.a2.length + s.a3.length + s.a4.length + s.a5.length +
    s.a6.length + s.a7.length

/-- Longest register.

Source: derived here. -/
def R8.mx (s : R8) : ℕ :=
  max s.a0.length (max s.a1.length (max s.a2.length (max s.a3.length (max s.a4.length
    (max s.a5.length (max s.a6.length s.a7.length))))))

theorem R8.enc_le_tot (s : R8) : (bitEncode s).length ≤ 6 * s.tot + 7 := by
  rw [R8.length_enc_eq]; unfold R8.tot; omega

theorem R8.tot_le_enc (s : R8) : s.tot ≤ (bitEncode s).length := by
  rw [R8.length_enc_eq]; unfold R8.tot; omega

theorem R8.enc_le_mx (s : R8) : (bitEncode s).length ≤ 48 * s.mx + 7 := by
  rw [R8.length_enc_eq]; unfold R8.mx; omega

theorem R8.mx_le_enc (s : R8) : s.mx ≤ (bitEncode s).length := by
  rw [R8.length_enc_eq]; unfold R8.mx; omega

/-- If `M ≤ L ≤ K * M + K'` for encoded length `L` and `M` grows by at most `c` per step,
the encodings through the initial encoded length plus one steps are polynomially bounded.

Source: derived here. -/
theorem orbit_of_measure {β : Type} [BitstringEncoding β] (f : β → β) (M : β → ℕ)
    (K K' c : ℕ) (h1 : ∀ b, (bitEncode b).length ≤ K * M b + K')
    (h2 : ∀ b, M (f b) ≤ M b + c) (h3 : ∀ b, M b ≤ (bitEncode b).length) :
    ∃ q : Polynomial ℕ, ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ q.eval (bitEncode b).length := by
  refine ⟨Polynomial.C K * (Polynomial.X + Polynomial.C c * (Polynomial.X + 1)) +
    Polynomial.C K', fun b i hi => ?_⟩
  have hM : ∀ i, M (f^[i] b) ≤ M b + c * i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have := h2 (f^[i] b)
      rw [Nat.mul_succ]
      omega
  have e1 := h1 (f^[i] b)
  have e2 := hM i
  have e3 := h3 b
  have e4 : c * i ≤ c * ((bitEncode b).length + 1) := Nat.mul_le_mul_left c hi
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  calc (bitEncode (f^[i] b)).length ≤ K * M (f^[i] b) + K' := e1
    _ ≤ K * ((bitEncode b).length + c * ((bitEncode b).length + 1)) + K' := by
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_left
      omega

/-- Expressions over the eight registers. A bit is read as the head of a bit string, with the empty
string reading as `false`.

Source: derived here. -/
inductive E where
  /-- The contents of a register. -/
  | reg (i : ℕ) : E
  /-- A constant bit string. -/
  | const (l : List Bool) : E
  /-- Drop the first bit. -/
  | tail (e : E) : E
  /-- The first bit, as a one-bit string. -/
  | head (e : E) : E
  /-- Concatenation. -/
  | app (e₁ e₂ : E) : E
  /-- Whether a string is empty, as a one-bit string. -/
  | isNil (e : E) : E
  /-- Conditional on the first bit of the first expression. -/
  | ite (c e₁ e₂ : E) : E
  /-- A function of three bits. -/
  | fn (f : Bool → Bool → Bool → List Bool) (a b c : E) : E
  /-- A raw implementation applied to one string. -/
  | call1 (F : List Bool → List Bool) (hF : Rep F) (a : E) : E
  /-- A raw implementation applied to two strings. -/
  | call2 (F : List Bool × List Bool → List Bool) (hF : Rep F) (a b : E) : E
  /-- A raw implementation applied to three strings. -/
  | call3 (F : List Bool × List Bool × List Bool → List Bool) (hF : Rep F) (a b c : E) : E

/-- The value of an expression.

Source: derived here. -/
def E.eval : E → R8 → List Bool
  | .reg i, s => s.get i
  | .const l, _ => l
  | .tail e, s => (e.eval s).tail
  | .head e, s => [(e.eval s).headD false]
  | .app e₁ e₂, s => e₁.eval s ++ e₂.eval s
  | .isNil e, s => [(e.eval s).isEmpty]
  | .ite c e₁ e₂, s => if (c.eval s).headD false then e₁.eval s else e₂.eval s
  | .fn f a b c, s => f ((a.eval s).headD false) ((b.eval s).headD false) ((c.eval s).headD false)
  | .call1 F _ a, s => F (a.eval s)
  | .call2 F _ a b, s => F (a.eval s, b.eval s)
  | .call3 F _ a b c, s => F (a.eval s, b.eval s, c.eval s)

theorem rep_single : Rep (fun b : Bool => [b]) :=
  Rep.ofBounded _ 1 (fun b => by simp [bitEncode_bool])

theorem rep_headBit : Rep (fun l : List Bool => l.headD false) := Rep.headD false

theorem E.rep_eval : ∀ e : E, Rep e.eval
  | .reg i => R8.rep_get i
  | .const l => Rep.const l
  | .tail e => Rep.comp (f := e.eval) (g := List.tail) e.rep_eval Rep.tail
  | .head e => Rep.comp (f := e.eval) (g := fun l : List Bool => [l.headD false]) e.rep_eval
      (Rep.comp (f := fun l : List Bool => l.headD false) (g := fun b : Bool => [b]) rep_headBit
        rep_single)
  | .app e₁ e₂ => Rep.comp (f := fun s => (e₁.eval s, e₂.eval s))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (Rep.pair e₁.rep_eval e₂.rep_eval) Rep.append
  | .isNil e => Rep.comp (f := e.eval) (g := fun l : List Bool => [l.isEmpty]) e.rep_eval
      (Rep.comp (f := fun l : List Bool => l.isEmpty) (g := fun b : Bool => [b]) Rep.isEmpty
        rep_single)
  | .ite c e₁ e₂ => Rep.cond (c := fun s => (c.eval s).headD false)
      (Rep.comp (f := c.eval) (g := fun l : List Bool => l.headD false) c.rep_eval rep_headBit)
      e₁.rep_eval e₂.rep_eval
  | .fn f a b c =>
    have hb : Rep (fun p : Bool × Bool × Bool => f p.1 p.2.1 p.2.2) :=
      Rep.ofBounded _ 7 (fun p => by
        obtain ⟨a, b, c⟩ := p
        simp [bitEncode_pair, bitEncode_bool, length_delimit])
    Rep.comp (f := fun s => ((a.eval s).headD false, (b.eval s).headD false,
        (c.eval s).headD false))
      (g := fun p : Bool × Bool × Bool => f p.1 p.2.1 p.2.2)
      (Rep.pair (Rep.comp (f := a.eval) (g := fun l : List Bool => l.headD false) a.rep_eval
          rep_headBit)
        (Rep.pair (Rep.comp (f := b.eval) (g := fun l : List Bool => l.headD false) b.rep_eval
            rep_headBit)
          (Rep.comp (f := c.eval) (g := fun l : List Bool => l.headD false) c.rep_eval
            rep_headBit))) hb
  | .call1 F hF a => Rep.comp (f := a.eval) (g := F) a.rep_eval hF
  | .call2 F hF a b => Rep.comp (f := fun s => (a.eval s, b.eval s)) (g := F)
      (Rep.pair a.rep_eval b.rep_eval) hF
  | .call3 F hF a b c => Rep.comp (f := fun s => (a.eval s, b.eval s, c.eval s)) (g := F)
      (Rep.pair a.rep_eval (Rep.pair b.rep_eval c.rep_eval)) hF

/-- One step of a register machine: every register is recomputed from the old registers.

Source: derived here. -/
def runStep (P : ℕ → E) (s : R8) : R8 :=
  ⟨(P 0).eval s, (P 1).eval s, (P 2).eval s, (P 3).eval s, (P 4).eval s, (P 5).eval s,
    (P 6).eval s, (P 7).eval s⟩

theorem rep_runStep (P : ℕ → E) : Rep (runStep P) :=
  R8.rep_mk (E.rep_eval _) (E.rep_eval _) (E.rep_eval _) (E.rep_eval _) (E.rep_eval _)
    (E.rep_eval _) (E.rep_eval _) (E.rep_eval _)

/-- **Polynomial-time register loop.** Run for one more step than the encoded length of
the initial state. For each state require `M ≤ L ≤ K * M + K'`, where `L` is its encoded
length, and bound the increase of `M` in one step by `c`.

Source: derived here. -/
theorem isPolyTime_loop {α γ : Type} [BitstringEncoding α] [BitstringEncoding γ]
    {init : α → R8} (hi : Rep init) (P : ℕ → E) (M : R8 → ℕ) (K K' c : ℕ)
    (h1 : ∀ s, (bitEncode s).length ≤ K * M s + K') (h2 : ∀ s, M (runStep P s) ≤ M s + c)
    (h3 : ∀ s, M s ≤ (bitEncode s).length) {out : R8 → γ} (ho : Rep out) :
    IsPolyTime (fun a => out ((runStep P)^[(bitEncode (init a)).length + 1] (init a))) := by
  obtain ⟨q, hq⟩ := orbit_of_measure (runStep P) M K K' c h1 h2 h3
  exact isPolyTime_fueled hi.isPolyTime (rep_runStep P).isPolyTime q hq ho.isPolyTime

end Cslib.Complexity.PolynomialEncoding.Fueled
