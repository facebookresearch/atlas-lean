/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
public import CSLibExt.Computability.Complexity.PolynomialEncoding.RegisterMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BitsVal
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledOracle
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Binary arithmetic on bit strings by register machines

Addition, comparison, predecessor, normalization and multiplication of little-endian bit strings
(possibly with high zero bits), each given by a register machine run for one more step than
the length of its initial encoding. Each has a raw implementation, so they compose.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

export Cslib.Complexity.Karp.SSVerify (carry)

/-- Whether the adder still has a digit or a carry to process.

Source: derived here. -/
def addActive : E :=
  .fn (fun nx ny c => [!(nx && ny && !c)]) (.isNil (.reg 0)) (.isNil (.reg 1)) (.head (.reg 2))

/-- Program of the adder: registers are the two operands, the carry and the output.

Source: derived here. -/
def addP : ℕ → E
  | 0 => .ite addActive (.tail (.reg 0)) (.reg 0)
  | 1 => .ite addActive (.tail (.reg 1)) (.reg 1)
  | 2 => .ite addActive (.fn (fun x y c => [carry x y c]) (.head (.reg 0)) (.head (.reg 1))
      (.head (.reg 2))) (.reg 2)
  | 3 => .ite addActive (.app (.reg 3) (.fn (fun x y c => [x ^^ y ^^ c]) (.head (.reg 0))
      (.head (.reg 1)) (.head (.reg 2)))) (.reg 3)
  | i => .reg i

/-- State of the adder: the two operands, the carry and the output so far.

Source: derived here. -/
def addSt (xs ys : List Bool) (c : Bool) (out : List Bool) : R8 :=
  ⟨xs, ys, [c], out, [], [], [], []⟩

theorem addStep (xs ys : List Bool) (c : Bool) (out : List Bool) :
    runStep addP (addSt xs ys c out) =
      if (xs.isEmpty && ys.isEmpty && !c) = true then addSt xs ys c out
      else addSt xs.tail ys.tail (carry (xs.headD false) (ys.headD false) c)
        (out ++ [xs.headD false ^^ ys.headD false ^^ c]) := by
  rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> cases c <;>
    simp [runStep, addP, addActive, E.eval, R8.get, addSt, carry]

/-- The bits the adder writes in `k` steps.

Source: derived here. -/
def addF : ℕ → List Bool → List Bool → Bool → List Bool
  | 0, _, _, _ => []
  | k + 1, xs, ys, c =>
    if (xs.isEmpty && ys.isEmpty && !c) = true then []
    else (xs.headD false ^^ ys.headD false ^^ c) ::
      addF k xs.tail ys.tail (carry (xs.headD false) (ys.headD false) c)

theorem addF_stop (k : ℕ) (xs ys : List Bool) (c : Bool)
    (h : (xs.isEmpty && ys.isEmpty && !c) = true) : addF k xs ys c = [] := by
  cases k with
  | zero => rfl
  | succ k => simp [addF, h]

theorem addF_go (k : ℕ) (xs ys : List Bool) (c : Bool)
    (h : ¬ (xs.isEmpty && ys.isEmpty && !c) = true) :
    addF (k + 1) xs ys c = (xs.headD false ^^ ys.headD false ^^ c) ::
      addF k xs.tail ys.tail (carry (xs.headD false) (ys.headD false) c) := by
  simp [addF, h]

theorem addRun (k : ℕ) : ∀ (xs ys : List Bool) (c : Bool) (out : List Bool),
    ((runStep addP)^[k] (addSt xs ys c out)).a3 = out ++ addF k xs ys c := by
  induction k with
  | zero => intro xs ys c out; simp [addSt, addF]
  | succ k ih =>
    intro xs ys c out
    rw [Function.iterate_succ_apply, addStep]
    by_cases h : (xs.isEmpty && ys.isEmpty && !c) = true
    · simp only [h, ↓reduceIte]
      rw [ih, addF_stop _ _ _ _ h]
      simp [addF_stop _ _ _ _ h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [addF, h]

theorem bitsVal_eq_head_tail (xs : List Bool) :
    bitsVal xs = (xs.headD false).toNat + 2 * bitsVal xs.tail := by
  cases xs <;> simp

theorem full_adder (x y c : Bool) :
    x.toNat + y.toNat + c.toNat = (x ^^ y ^^ c).toNat + 2 * (carry x y c).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

theorem bitsVal_addF : ∀ (k : ℕ) (xs ys : List Bool) (c : Bool),
    max xs.length ys.length + 1 ≤ k →
      bitsVal (addF k xs ys c) = bitsVal xs + bitsVal ys + c.toNat := by
  intro k
  induction k with
  | zero => intro xs ys c h; omega
  | succ k ih =>
    intro xs ys c h
    by_cases hs : (xs.isEmpty && ys.isEmpty && !c) = true
    · rw [addF_stop _ _ _ _ hs]
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      rfl
    · by_cases hb : xs = [] ∧ ys = []
      · obtain ⟨rfl, rfl⟩ := hb
        have hc : c = true := by simpa using hs
        subst hc
        have : addF k [] [] false = [] := addF_stop _ _ _ _ (by simp)
        simp [addF, this, carry]
      · have hne : 1 ≤ max xs.length ys.length := by
          rcases not_and_or.mp hb with h1 | h1
          · have := List.length_pos_iff.mpr h1; omega
          · have := List.length_pos_iff.mpr h1; omega
        have ih' := ih xs.tail ys.tail (carry (xs.headD false) (ys.headD false) c) (by
          simp only [List.length_tail]; omega)
        rw [addF_go _ _ _ _ hs]
        simp only [bitsVal_cons, ih']
        have := full_adder (xs.headD false) (ys.headD false) c
        rw [bitsVal_eq_head_tail xs, bitsVal_eq_head_tail ys]
        omega

theorem length_addF : ∀ (k : ℕ) (xs ys : List Bool) (c : Bool),
    (addF k xs ys c).length ≤ max xs.length ys.length + 1 := by
  intro k
  induction k with
  | zero => intro xs ys c; simp [addF]
  | succ k ih =>
    intro xs ys c
    by_cases hs : (xs.isEmpty && ys.isEmpty && !c) = true
    · rw [addF_stop _ _ _ _ hs]; simp
    · by_cases hb : xs = [] ∧ ys = []
      · obtain ⟨rfl, rfl⟩ := hb
        have hc : c = true := by simpa using hs
        subst hc
        have : addF k [] [] (carry false false true) = [] := addF_stop _ _ _ _ (by simp [carry])
        simp [addF, this]
      · have hne : 1 ≤ max xs.length ys.length := by
          rcases not_and_or.mp hb with h1 | h1
          · have := List.length_pos_iff.mpr h1; omega
          · have := List.length_pos_iff.mpr h1; omega
        have ih' := ih xs.tail ys.tail (carry (xs.headD false) (ys.headD false) c)
        rw [addF_go _ _ _ _ hs]
        simp only [List.length_cons]
        simp only [List.length_tail] at ih'
        omega

/-- Little-endian binary addition of bit strings.

Source: derived here. -/
def addBits (xs ys : List Bool) : List Bool :=
  ((runStep addP)^[(bitEncode (addSt xs ys false [])).length + 1] (addSt xs ys false [])).a3

theorem addSt_enc_len (xs ys : List Bool) :
    (bitEncode (addSt xs ys false [])).length = 6 * (xs.length + ys.length) + 13 := by
  rw [R8.length_enc_eq]
  simp [addSt]
  omega

theorem addBits_eq (xs ys : List Bool) : addBits xs ys = addF
    ((bitEncode (addSt xs ys false [])).length + 1) xs ys false := by
  rw [addBits, addRun]; simp

theorem bitsVal_addBits (xs ys : List Bool) :
    bitsVal (addBits xs ys) = bitsVal xs + bitsVal ys := by
  rw [addBits_eq, bitsVal_addF]
  · simp
  · rw [addSt_enc_len]; omega

theorem length_addBits (xs ys : List Bool) :
    (addBits xs ys).length ≤ max xs.length ys.length + 1 := by
  rw [addBits_eq]; exact length_addF _ _ _ _

theorem addP_tot (s : R8) : (runStep addP s).tot ≤ s.tot + 2 := by
  unfold R8.tot
  simp only [runStep, addP, E.eval, addActive, R8.get]
  split_ifs <;> simp; omega

theorem isPolyTime_addBits : IsPolyTime (fun p : List Bool × List Bool => addBits p.1 p.2) := by
  have hi : Rep (fun p : List Bool × List Bool => addSt p.1 p.2 false []) :=
    R8.rep_mk (g0 := fun p : List Bool × List Bool => p.1)
      (g1 := fun p : List Bool × List Bool => p.2)
      (g2 := fun _ => [false]) (g3 := fun _ => ([] : List Bool))
      (g4 := fun _ => ([] : List Bool)) (g5 := fun _ => ([] : List Bool))
      (g6 := fun _ => ([] : List Bool)) (g7 := fun _ => ([] : List Bool))
      Rep.fst Rep.snd (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _)
      (Rep.const _)
  exact isPolyTime_loop hi addP R8.tot 6 7 2 R8.enc_le_tot addP_tot R8.tot_le_enc
    (out := fun s : R8 => s.a3) (R8.rep_get 3)

theorem Rep.addBits : Rep (fun p : List Bool × List Bool => addBits p.1 p.2) :=
  Rep.of_pair isPolyTime_addBits

/-! ### Comparison -/

/-- Program of the comparison: the registers are the two operands, the verdict of the
highest differing digit seen so far, and the equality flag.

Source: derived here. -/
def cmpP : ℕ → E
  | 0 => .tail (.reg 0)
  | 1 => .tail (.reg 1)
  | 2 => .fn (fun x y l => [if x == y then l else y]) (.head (.reg 0)) (.head (.reg 1))
      (.head (.reg 2))
  | 3 => .fn (fun x y e => [e && (x == y)]) (.head (.reg 0)) (.head (.reg 1)) (.head (.reg 3))
  | i => .reg i

/-- State of the comparison: the two operands, the verdict and the equality flag.

Source: derived here. -/
def cmpSt (xs ys : List Bool) (l e : Bool) : R8 := ⟨xs, ys, [l], [e], [], [], [], []⟩

theorem cmpStep (xs ys : List Bool) (l e : Bool) :
    runStep cmpP (cmpSt xs ys l e) =
      cmpSt xs.tail ys.tail (if xs.headD false == ys.headD false then l else ys.headD false)
        (e && (xs.headD false == ys.headD false)) := by
  simp [runStep, cmpP, E.eval, R8.get, cmpSt]

/-- The verdict and the equality flag after the given number of comparison steps.

Source: derived here. -/
def cmpRes : ℕ → List Bool → List Bool → Bool → Bool → Bool × Bool
  | 0, _, _, l, e => (l, e)
  | k + 1, xs, ys, l, e =>
    cmpRes k xs.tail ys.tail (if xs.headD false == ys.headD false then l else ys.headD false)
      (e && (xs.headD false == ys.headD false))

theorem cmpRun (k : ℕ) : ∀ (xs ys : List Bool) (l e : Bool),
    (((runStep cmpP)^[k] (cmpSt xs ys l e)).a2.headD false,
      ((runStep cmpP)^[k] (cmpSt xs ys l e)).a3.headD false) = cmpRes k xs ys l e := by
  induction k with
  | zero => intro xs ys l e; simp [cmpSt, cmpRes]
  | succ k ih =>
    intro xs ys l e
    rw [Function.iterate_succ_apply, cmpStep, ih]
    rfl

theorem cmp_arith (x y l : Bool) (a b : ℕ) :
    (if a = b then (if (x == y) = true then l else y) else decide (a < b)) =
      if x.toNat + 2 * a = y.toNat + 2 * b then l
      else decide (x.toNat + 2 * a < y.toNat + 2 * b) := by
  cases x <;> cases y <;> by_cases hab : a = b <;> by_cases hlt : a < b <;>
    simp [hab, hlt] <;> split_ifs <;> omega

theorem cmp_arith2 (x y e : Bool) (a b : ℕ) :
    (e && (x == y) && decide (a = b)) = (e && decide (x.toNat + 2 * a = y.toNat + 2 * b)) := by
  cases x <;> cases y <;> cases e <;> by_cases hab : a = b <;> simp [hab] <;> omega

theorem cmpRes_spec : ∀ (k : ℕ) (xs ys : List Bool) (l e : Bool),
    max xs.length ys.length ≤ k →
      (cmpRes k xs ys l e).1 =
        (if bitsVal xs = bitsVal ys then l else decide (bitsVal xs < bitsVal ys)) ∧
      (cmpRes k xs ys l e).2 = (e && decide (bitsVal xs = bitsVal ys)) := by
  intro k
  induction k with
  | zero =>
    intro xs ys l e h
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst hx hy
    simp [cmpRes]
  | succ k ih =>
    intro xs ys l e h
    have h' : max xs.tail.length ys.tail.length ≤ k := by simp only [List.length_tail]; omega
    obtain ⟨h1, h2⟩ := ih xs.tail ys.tail
      (if xs.headD false == ys.headD false then l else ys.headD false)
      (e && (xs.headD false == ys.headD false)) h'
    rw [cmpRes]
    rw [bitsVal_eq_head_tail xs, bitsVal_eq_head_tail ys]
    generalize xs.headD false = x at *
    generalize ys.headD false = y at *
    generalize bitsVal xs.tail = a at *
    generalize bitsVal ys.tail = b at *
    constructor
    · rw [h1]
      exact cmp_arith _ _ _ _ _
    · rw [h2]
      exact cmp_arith2 _ _ _ _ _

/-- Compare two bit strings: strictly less, and equal.

Source: derived here. -/
def cmpBits (xs ys : List Bool) : Bool × Bool :=
  let s := (runStep cmpP)^[(bitEncode (cmpSt xs ys false true)).length + 1]
    (cmpSt xs ys false true)
  (s.a2.headD false, s.a3.headD false)

theorem cmpSt_enc_len (xs ys : List Bool) (l e : Bool) :
    (bitEncode (cmpSt xs ys l e)).length = 6 * (xs.length + ys.length) + 19 := by
  rw [R8.length_enc_eq]
  simp [cmpSt]
  omega

theorem cmpBits_spec (xs ys : List Bool) :
    (cmpBits xs ys).1 = decide (bitsVal xs < bitsVal ys) ∧
      (cmpBits xs ys).2 = decide (bitsVal xs = bitsVal ys) := by
  have h := cmpRun ((bitEncode (cmpSt xs ys false true)).length + 1) xs ys false true
  have hs := cmpRes_spec ((bitEncode (cmpSt xs ys false true)).length + 1) xs ys false true
    (by rw [cmpSt_enc_len]; omega)
  have e1 : (cmpBits xs ys) = cmpRes ((bitEncode (cmpSt xs ys false true)).length + 1) xs ys
      false true := h
  rw [e1]
  obtain ⟨h1, h2⟩ := hs
  rw [h1, h2]
  constructor
  · by_cases hlt : bitsVal xs = bitsVal ys <;> simp [hlt]
  · simp

theorem cmpP_tot (s : R8) : (runStep cmpP s).tot ≤ s.tot + 2 := by
  unfold R8.tot
  simp only [runStep, cmpP, E.eval, R8.get]
  simp
  omega

theorem isPolyTime_cmpBits :
    IsPolyTime (fun p : List Bool × List Bool => cmpBits p.1 p.2) := by
  have hi : Rep (fun p : List Bool × List Bool => cmpSt p.1 p.2 false true) :=
    R8.rep_mk (g0 := fun p : List Bool × List Bool => p.1)
      (g1 := fun p : List Bool × List Bool => p.2)
      (g2 := fun _ => [false]) (g3 := fun _ => [true])
      (g4 := fun _ => ([] : List Bool)) (g5 := fun _ => ([] : List Bool))
      (g6 := fun _ => ([] : List Bool)) (g7 := fun _ => ([] : List Bool))
      Rep.fst Rep.snd (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _)
      (Rep.const _)
  exact isPolyTime_loop hi cmpP R8.tot 6 7 2 R8.enc_le_tot cmpP_tot R8.tot_le_enc
    (out := fun s : R8 => (s.a2.headD false, s.a3.headD false))
    (Rep.pair (Rep.comp (f := fun s : R8 => s.a2) (g := fun l : List Bool => l.headD false)
        (R8.rep_get 2) (Rep.headD false))
      (Rep.comp (f := fun s : R8 => s.a3) (g := fun l : List Bool => l.headD false)
        (R8.rep_get 3) (Rep.headD false)))

theorem Rep.cmpBits : Rep (fun p : List Bool × List Bool => cmpBits p.1 p.2) :=
  Rep.of_pair isPolyTime_cmpBits

/-! ### Predecessor -/

/-- Whether the predecessor still has a digit to process.

Source: derived here. -/
def predActive : E := .fn (fun nx _ _ => [!nx]) (.isNil (.reg 0)) (.const []) (.const [])

/-- Program of the predecessor: the registers are the operand, the borrow and the output.

Source: derived here. -/
def predP : ℕ → E
  | 0 => .ite predActive (.tail (.reg 0)) (.reg 0)
  | 1 => .ite predActive (.fn (fun x b _ => [b && !x]) (.head (.reg 0)) (.head (.reg 1))
      (.const [])) (.reg 1)
  | 2 => .ite predActive (.app (.reg 2) (.fn (fun x b _ => [x ^^ b]) (.head (.reg 0))
      (.head (.reg 1)) (.const []))) (.reg 2)
  | i => .reg i

/-- State of the predecessor: the operand, the borrow and the output so far.

Source: derived here. -/
def predSt (xs : List Bool) (b : Bool) (out : List Bool) : R8 := ⟨xs, [b], out, [], [], [], [], []⟩

theorem predStep_nil (b : Bool) (out : List Bool) :
    runStep predP (predSt [] b out) = predSt [] b out := by
  simp [runStep, predP, predActive, E.eval, R8.get, predSt]

theorem predStep_cons (x : Bool) (xs : List Bool) (b : Bool) (out : List Bool) :
    runStep predP (predSt (x :: xs) b out) = predSt xs (b && !x) (out ++ [x ^^ b]) := by
  simp [runStep, predP, predActive, E.eval, R8.get, predSt]

/-- The bits the predecessor machine writes in `k` steps.

Source: derived here. -/
def predF : ℕ → List Bool → Bool → List Bool
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | k + 1, x :: xs, b => (x ^^ b) :: predF k xs (b && !x)

theorem predF_nil (k : ℕ) (b : Bool) : predF k [] b = [] := by cases k <;> rfl

theorem predRun (k : ℕ) : ∀ (xs : List Bool) (b : Bool) (out : List Bool),
    ((runStep predP)^[k] (predSt xs b out)).a2 = out ++ predF k xs b := by
  induction k with
  | zero => intro xs b out; simp [predSt, predF]
  | succ k ih =>
    intro xs b out
    cases xs with
    | nil =>
      rw [Function.iterate_succ_apply, predStep_nil, ih]
      simp [predF_nil]
    | cons x xs =>
      rw [Function.iterate_succ_apply, predStep_cons, ih]
      simp [predF]

theorem bitsVal_predF : ∀ (k : ℕ) (xs : List Bool) (b : Bool), xs.length ≤ k →
    b.toNat ≤ bitsVal xs → bitsVal (predF k xs b) + b.toNat = bitsVal xs := by
  intro k
  induction k with
  | zero =>
    intro xs b h hb
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [predF] at hb ⊢
    simp [hb]
  | succ k ih =>
    intro xs b h hb
    cases xs with
    | nil => simp [predF] at hb ⊢; simp [hb]
    | cons x t =>
      simp only [bitsVal_cons] at hb
      simp only [predF, bitsVal_cons]
      have hl : t.length ≤ k := by simp at h; omega
      have h2 : (b && !x).toNat ≤ bitsVal t := by
        cases x <;> cases b <;> simp at hb ⊢
        omega
      have := ih t (b && !x) hl h2
      cases x <;> cases b <;> simp at this hb ⊢ <;> omega

theorem length_predF (k : ℕ) (xs : List Bool) (b : Bool) : (predF k xs b).length ≤ xs.length := by
  induction k generalizing xs b with
  | zero => simp [predF]
  | succ k ih =>
    cases xs with
    | nil => simp [predF_nil]
    | cons x t => simp only [predF, List.length_cons]; have := ih t (b && !x); omega

/-- Predecessor of a bit string, correct on nonzero values.

Source: derived here. -/
def predBits (xs : List Bool) : List Bool :=
  ((runStep predP)^[(bitEncode (predSt xs true [])).length + 1] (predSt xs true [])).a2

theorem predSt_enc_len (xs : List Bool) (b : Bool) :
    (bitEncode (predSt xs b [])).length = 6 * xs.length + 13 := by
  rw [R8.length_enc_eq]
  simp [predSt]
  omega

theorem predBits_eq (xs : List Bool) :
    predBits xs = predF ((bitEncode (predSt xs true [])).length + 1) xs true := by
  rw [predBits, predRun]; simp

theorem bitsVal_predBits (xs : List Bool) (h : 1 ≤ bitsVal xs) :
    bitsVal (predBits xs) + 1 = bitsVal xs := by
  rw [predBits_eq]
  have := bitsVal_predF ((bitEncode (predSt xs true [])).length + 1) xs true
    (by rw [predSt_enc_len]; omega) (by simpa using h)
  simpa using this

theorem length_predBits (xs : List Bool) : (predBits xs).length ≤ xs.length := by
  rw [predBits_eq]; exact length_predF _ _ _

theorem predP_tot (s : R8) : (runStep predP s).tot ≤ s.tot + 2 := by
  unfold R8.tot
  simp only [runStep, predP, E.eval, predActive, R8.get]
  split_ifs <;> simp
  omega

theorem isPolyTime_predBits : IsPolyTime predBits := by
  have hi : Rep (fun xs : List Bool => predSt xs true []) :=
    R8.rep_mk (g0 := fun xs : List Bool => xs)
      (g1 := fun _ => [true]) (g2 := fun _ => ([] : List Bool))
      (g3 := fun _ => ([] : List Bool))
      (g4 := fun _ => ([] : List Bool)) (g5 := fun _ => ([] : List Bool))
      (g6 := fun _ => ([] : List Bool)) (g7 := fun _ => ([] : List Bool))
      Rep.id (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _)
      (Rep.const _) (Rep.const _)
  exact isPolyTime_loop hi predP R8.tot 6 7 2 R8.enc_le_tot predP_tot R8.tot_le_enc
    (out := fun s : R8 => s.a2) (R8.rep_get 2)

theorem Rep.predBits : Rep predBits := Rep.of_list isPolyTime_predBits

/-! ### Stripping high zeros -/

/-- Whether the normalizer still has a digit to process.

Source: derived here. -/
abbrev canonActive : E := predActive

/-- Program that strips the high zeros of a numeral: the registers are the digits still to read,
the output and the zeros held back.

Source: derived here. -/
def canonP : ℕ → E
  | 0 => .ite canonActive (.tail (.reg 0)) (.reg 0)
  | 1 => .ite canonActive (.ite (.head (.reg 0)) (.app (.reg 1) (.app (.reg 2) (.const [true])))
      (.reg 1)) (.reg 1)
  | 2 => .ite canonActive (.ite (.head (.reg 0)) (.const []) (.app (.reg 2) (.const [false])))
      (.reg 2)
  | i => .reg i

/-- State of the normalizer: the digits still to read, the output and the zeros held back.

Source: derived here. -/
def canonSt (todo out z : List Bool) : R8 := ⟨todo, out, z, [], [], [], [], []⟩

theorem canonStep_nil (out z : List Bool) :
    runStep canonP (canonSt [] out z) = canonSt [] out z := by
  simp [runStep, canonP, canonActive, predActive, E.eval, R8.get, canonSt]

theorem canonStep_cons (b : Bool) (t out z : List Bool) :
    runStep canonP (canonSt (b :: t) out z) =
      if b then canonSt t (out ++ z ++ [true]) [] else canonSt t out (z ++ [false]) := by
  cases b <;> simp [runStep, canonP, canonActive, predActive, E.eval, R8.get, canonSt]

/-- The final output and pending zeros of the normalizing loop.

Source: derived here. -/
def canonLoop : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], out, z => (out, z)
  | b :: t, out, z =>
    if b then canonLoop t (out ++ z ++ [true]) [] else canonLoop t out (z ++ [false])

theorem canonRun : ∀ (todo : List Bool) (k : ℕ), todo.length ≤ k → ∀ (out z : List Bool),
    ((runStep canonP)^[k] (canonSt todo out z)).a1 = (canonLoop todo out z).1 := by
  intro todo
  induction todo with
  | nil =>
    intro k _ out z
    rw [Function.iterate_fixed (canonStep_nil out z)]
    rfl
  | cons b t ih =>
    intro k hk out z
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply, canonStep_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, canonLoop]
      exact ih k' (by simp at hk; omega) out (z ++ [false])
    · simp only [↓reduceIte, canonLoop]
      exact ih k' (by simp at hk; omega) (out ++ z ++ [true]) []

theorem canonLoop_out : ∀ (todo out z : List Bool),
    (canonLoop todo out z).1 = if canonF todo = [] then out else out ++ z ++ canonF todo := by
  intro todo
  induction todo with
  | nil => intro out z; simp [canonLoop, show canonF [] = [] from rfl]
  | cons b t ih =>
    intro out z
    cases b
    · simp only [canonLoop, Bool.false_eq_true, ↓reduceIte, ih, canonF_cons]
      by_cases h : canonF t = [] <;> simp [h]
    · simp only [canonLoop, ↓reduceIte, ih, canonF_cons]
      by_cases h : canonF t = [] <;> simp [h]

/-- The output of the register machine `canonP` on a bit string: the string without its high zero
bits, `canonF l`.

Source: derived here. -/
private def canonBits (l : List Bool) : List Bool :=
  ((runStep canonP)^[(bitEncode (canonSt l [] [])).length + 1] (canonSt l [] [])).a1

theorem canonSt_enc_len (l : List Bool) :
    (bitEncode (canonSt l [] [])).length = 6 * l.length + 7 := by
  rw [R8.length_enc_eq]
  simp [canonSt]

private theorem canonBits_eq (l : List Bool) : canonBits l = canonF l := by
  rw [canonBits, canonRun l _ (by rw [canonSt_enc_len]; omega), canonLoop_out]
  simp

theorem canonP_tot (s : R8) : (runStep canonP s).tot ≤ s.tot := by
  unfold R8.tot
  by_cases h0 : s.a0 = []
  · simp [runStep, canonP, E.eval, canonActive, predActive, R8.get, h0]
  · have := List.length_pos_iff.mpr h0
    simp only [runStep, canonP, E.eval, canonActive, predActive, R8.get]
    split_ifs <;> simp <;> omega

/-- Stripping the high zero bits of a bit string is polynomial-time, by a register machine.

Source: derived here. -/
theorem isPolyTime_canonF : IsPolyTime canonF := by
  have h : canonBits = canonF := funext canonBits_eq
  rw [← h]
  have hi : Rep (fun xs : List Bool => canonSt xs [] []) :=
    R8.rep_mk (g0 := fun xs : List Bool => xs)
      (g1 := fun _ => ([] : List Bool)) (g2 := fun _ => ([] : List Bool))
      (g3 := fun _ => ([] : List Bool))
      (g4 := fun _ => ([] : List Bool)) (g5 := fun _ => ([] : List Bool))
      (g6 := fun _ => ([] : List Bool)) (g7 := fun _ => ([] : List Bool))
      Rep.id (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _) (Rep.const _)
      (Rep.const _) (Rep.const _)
  exact isPolyTime_loop hi canonP R8.tot 6 7 0 R8.enc_le_tot canonP_tot R8.tot_le_enc
    (out := fun s : R8 => s.a1) (R8.rep_get 1)

theorem Rep.canonF : Rep canonF := Rep.of_list isPolyTime_canonF

/-! ### Multiplication -/

/-- Whether the multiplier still has a digit of the second factor to process.

Source: derived here. -/
def mulActive : E := .fn (fun nx _ _ => [!nx]) (.isNil (.reg 2)) (.const []) (.const [])

/-- Program of the multiplier: the registers are the accumulator, the shifted first factor and the
digits of the second factor still to read.

Source: derived here. -/
def mulP : ℕ → E
  | 0 => .ite mulActive (.ite (.head (.reg 2))
      (.call2 (fun p : List Bool × List Bool => addBits p.1 p.2) Rep.addBits (.reg 0) (.reg 1))
      (.reg 0)) (.reg 0)
  | 1 => .ite mulActive (.app (.const [false]) (.reg 1)) (.reg 1)
  | 2 => .ite mulActive (.tail (.reg 2)) (.reg 2)
  | i => .reg i

/-- State of the multiplier: the accumulator, the shifted first factor and the digits of the
second factor still to read.

Source: derived here. -/
def mulSt (acc a ys : List Bool) : R8 := ⟨acc, a, ys, [], [], [], [], []⟩

theorem mulStep_nil (acc a : List Bool) : runStep mulP (mulSt acc a []) = mulSt acc a [] := by
  simp [runStep, mulP, mulActive, E.eval, R8.get, mulSt]

theorem mulStep_cons (y : Bool) (ys acc a : List Bool) :
    runStep mulP (mulSt acc a (y :: ys)) =
      mulSt (if y then addBits acc a else acc) (false :: a) ys := by
  cases y <;> simp [runStep, mulP, mulActive, E.eval, R8.get, mulSt]

/-- The accumulator after the loop has consumed the multiplier.

Source: derived here. -/
def mulF : List Bool → List Bool → List Bool → List Bool
  | acc, _, [] => acc
  | acc, a, y :: ys => mulF (if y then addBits acc a else acc) (false :: a) ys

theorem mulRun : ∀ (ys : List Bool) (k : ℕ), ys.length ≤ k → ∀ (acc a : List Bool),
    ((runStep mulP)^[k] (mulSt acc a ys)).a0 = mulF acc a ys := by
  intro ys
  induction ys with
  | nil =>
    intro k _ acc a
    rw [Function.iterate_fixed (mulStep_nil acc a)]
    rfl
  | cons y t ih =>
    intro k hk acc a
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply, mulStep_cons]
    exact ih k' (by simp at hk; omega) _ _

theorem bitsVal_mulF : ∀ (ys acc a : List Bool),
    bitsVal (mulF acc a ys) = bitsVal acc + bitsVal a * bitsVal ys := by
  intro ys
  induction ys with
  | nil => intro acc a; simp [mulF]
  | cons y t ih =>
    intro acc a
    rw [mulF, ih]
    cases y
    · simp; ring
    · simp [bitsVal_addBits]; ring

/-- Multiplication of bit strings by a register machine.

Source: derived here. -/
def mulBits (xs ys : List Bool) : List Bool :=
  ((runStep mulP)^[(bitEncode (mulSt [] xs ys)).length + 1] (mulSt [] xs ys)).a0

theorem mulSt_enc_len (acc a ys : List Bool) :
    (bitEncode (mulSt acc a ys)).length = 6 * (acc.length + a.length + ys.length) + 7 := by
  rw [R8.length_enc_eq]
  simp [mulSt]

theorem bitsVal_mulBits (xs ys : List Bool) :
    bitsVal (mulBits xs ys) = bitsVal xs * bitsVal ys := by
  rw [mulBits, mulRun ys _ (by rw [mulSt_enc_len]; omega), bitsVal_mulF]
  simp

theorem mulP_mx (s : R8) : (runStep mulP s).mx ≤ s.mx + 1 := by
  unfold R8.mx
  simp only [runStep, mulP, E.eval, mulActive, R8.get]
  have := length_addBits s.a0 s.a1
  split_ifs <;> simp <;> omega

theorem isPolyTime_mulBits : IsPolyTime (fun p : List Bool × List Bool => mulBits p.1 p.2) := by
  have hi : Rep (fun p : List Bool × List Bool => mulSt [] p.1 p.2) :=
    R8.rep_mk (g0 := fun _ => ([] : List Bool)) (g1 := fun p : List Bool × List Bool => p.1)
      (g2 := fun p : List Bool × List Bool => p.2)
      (g3 := fun _ => ([] : List Bool))
      (g4 := fun _ => ([] : List Bool)) (g5 := fun _ => ([] : List Bool))
      (g6 := fun _ => ([] : List Bool)) (g7 := fun _ => ([] : List Bool))
      (Rep.const _) Rep.fst Rep.snd (Rep.const _) (Rep.const _) (Rep.const _)
      (Rep.const _) (Rep.const _)
  exact isPolyTime_loop hi mulP R8.mx 48 7 1 R8.enc_le_mx mulP_mx R8.mx_le_enc
    (out := fun s : R8 => s.a0) (R8.rep_get 0)

theorem Rep.mulBits : Rep (fun p : List Bool × List Bool => mulBits p.1 p.2) :=
  Rep.of_pair isPolyTime_mulBits

/-! ### Natural numbers and bit strings -/

/-- A natural number as the little-endian bit string of its canonical numeral.

Source: derived here. -/
theorem Rep.natBits : Rep (fun n : ℕ => (Computability.encodeNat n : List Bool)) :=
  ⟨frameBits, isPolyTime_frameBits, fun n => by rw [frameBits_eq]; rfl⟩

/-- The natural number a bit string stands for.

Source: derived here. -/
theorem Rep.natOfBits : Rep (fun l : List Bool => bitsVal l) := by
  obtain ⟨Fc, hFc, hFce⟩ := Rep.canonF
  refine ⟨fun y => unframeBits (Fc y), hFc.comp isPolyTime_unframeBits, fun l => ?_⟩
  dsimp only
  rw [hFce, canonF_eq, unframeBits_encode]
  rfl

end Cslib.Complexity.PolynomialEncoding.Fueled
