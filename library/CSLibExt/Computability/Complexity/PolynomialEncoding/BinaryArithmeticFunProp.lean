/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Ring

/-!
# Binary arithmetic in polynomial time

Natural numbers are encoded in binary, least significant bit first (`Computability.encodeNat`). On
types with polynomial-time decoding, the following are polynomial-time and registered for `fun_prop`
in compositional form: the successor and predecessor, addition, multiplication, powers with a fixed
exponent, Mathlib's square-shell pairing `Nat.pair`, the comparisons `<`, `≤` and `=`, `Bool.toNat`,
the length of a list and the entry of a bit list at a binary index. `isPolyTime_range_of_le` gives
`List.range n` for a polynomial-time `n` bounded by a polynomial in the input length.

The successor, the predecessor and the conversion to the bit list are finite-state scans of the
encoding; addition and comparison iterate one step per bit (`isPolyTime_iterate_measure_const`);
multiplication shifts and adds (`isPolyTime_iterate_measure`); the length, indexing and ranges are
left folds (`isPolyTime_foldl`). Unary arithmetic on `List Unit` is in
`CSLibExt.Computability.Complexity.PolynomialEncoding.Arithmetic`.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open StreamScan Computability
open FrameLoop (length_bitEncode_bits)

private theorem length_bitEncode_nat (n : ℕ) : (bitEncode n).length = (encodeNat n).length := rfl

private theorem length_bitEncode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

theorem length_encodeNat_le_of_lt {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  rw [← length_bitEncode_nat, BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.2 h

theorem lt_two_pow_length_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [← length_bitEncode_nat, BinaryNatEncoding.length_bitEncode]
  exact Nat.lt_size_self n

theorem length_encodeNat_le_self (n : ℕ) : (encodeNat n).length ≤ n :=
  length_encodeNat_le_of_lt Nat.lt_two_pow_self

section conversions

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

private def bitsStep (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, b, false])

/-- **The bit list of a number is polynomial-time.** The map `n ↦ encodeNat n`, sending $n$ to
its binary digits, least significant first, is polynomial-time. -/
theorem isPolyTime_encodeNat : IsPolyTime fun n : ℕ => encodeNat n := by
  refine polyEncoded (polyScan bitsStep (fun _ => []) ()) (fun n => ?_)
  change scan bitsStep (fun _ => []) () (encodeNat n) = bitEncode (encodeNat n)
  generalize encodeNat n = u
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [scan, bitsStep]
    rw [ih]
    rfl

omit [Inhabited α] [PolyDecode α] in
@[fun_prop]
theorem isPolyTime_fun_encodeNat {f : α → ℕ} (hf : IsPolyTime f) :
    IsPolyTime fun a => encodeNat (f a) :=
  hf.comp isPolyTime_encodeNat

/-- **From the bit list to the number.** If `g` is polynomial-time and `g a` is the bit list
`encodeNat (h a)` for every `a`, then `h` is polynomial-time. -/
theorem isPolyTime_of_encodeNat {h : α → ℕ} {g : α → List Bool} (hg : IsPolyTime g)
    (he : ∀ a, g a = encodeNat (h a)) : IsPolyTime h :=
  polyEncoded ((PolyDecode.isPolyTime_raw hg).comp isPolyTime_unframeBits)
    (fun a => by simp [unframeBits_encode, he])

end conversions

/-! ### Successor and predecessor -/

section succ

variable {α : Type} [BitstringEncoding α]

private def incStep (c a : Bool) : Bool × List Bool := (a && c, [xor a c])

private theorem scan_incStep (c : Bool) (u : List Bool) :
    scan incStep (fun c => if c then [true] else []) c u =
      Cslib.Complexity.Karp.SSVerify.incB c u := by
  induction u generalizing c with
  | nil => rfl
  | cons a u ih =>
    simp only [scan, incStep]
    rw [ih]
    rfl

@[fun_prop]
theorem isPolyTime_fun_succ {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => f a + 1 := by
  have base : IsPolyTime fun n : ℕ => n + 1 :=
    polyEncoded (polyScan incStep (fun c => if c then [true] else []) true) (fun n => by
      rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat, scan_incStep,
        Cslib.Complexity.Karp.SSVerify.incB_encodeNat]
      rfl)
  exact hf.comp base

private def decStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem scan_decStep_copy (w : List Bool) : scan decStep (fun _ => []) 2 w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [scan, decStep]
    rw [ih]
    rfl

private theorem scan_decStep_pending (w : List Bool) :
    scan decStep (fun _ => []) 1 w = if w = [] then [] else false :: w := by
  cases w with
  | nil => rfl
  | cons b w =>
    simp only [scan, decStep, scan_decStep_copy]
    rfl

private theorem scan_decStep (n : ℕ) :
    scan decStep (fun _ => []) 0 (encodeNat n) = encodeNat (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    rw [TM2Recursive.encodeNat_eq_cons hn.ne']
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · have hpos : 0 < n / 2 := by omega
      simp only [h2, zero_ne_one, decide_false, scan, decStep]
      rw [ih _ (by omega), TM2Recursive.encodeNat_eq_cons (n := n - 1) (by omega)]
      simp only [List.singleton_append, List.cons.injEq]
      constructor
      · simp; omega
      · congr 1; omega
    · simp only [h2, decide_true, scan, decStep, List.nil_append, scan_decStep_pending]
      by_cases h0 : n / 2 = 0
      · have : n = 1 := by omega
        subst this
        rfl
      · have hne : encodeNat (n / 2) ≠ [] := by
          rw [TM2Recursive.encodeNat_eq_cons h0]
          simp
        rw [ite_eq_right hne, TM2Recursive.encodeNat_eq_cons (n := n - 1) (by omega)]
        simp only [List.cons.injEq]
        constructor
        · simp; omega
        · congr 1; omega

@[fun_prop]
theorem isPolyTime_fun_pred {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => f a - 1 := by
  have base : IsPolyTime fun n : ℕ => n - 1 :=
    polyEncoded (polyScan decStep (fun _ => []) 0) (fun n => scan_decStep n)
  exact hf.comp base

end succ

/-! ### Addition -/

open Cslib.Complexity.Karp.SSVerify (addB incB carry addB_encodeNat)

/-- One step of ripple-carry addition on (carry, bits, bits, output bits). -/
private def addStep (s : Bool × List Bool × List Bool × List Bool) :
    Bool × List Bool × List Bool × List Bool :=
  cond (s.2.1.isEmpty && s.2.2.1.isEmpty && !s.1) s
    (carry (s.2.1.headD false) (s.2.2.1.headD false) s.1, s.2.1.tail, s.2.2.1.tail,
      s.2.2.2 ++ [xor (xor (s.2.1.headD false) (s.2.2.1.headD false)) s.1])

private def addμ (s : Bool × List Bool × List Bool × List Bool) : ℕ :=
  s.2.1.length + s.2.2.1.length + s.1.toNat

private theorem addμ_zero {s : Bool × List Bool × List Bool × List Bool} (h : addμ s = 0) :
    s.1 = false ∧ s.2.1 = [] ∧ s.2.2.1 = [] := by
  rcases s with ⟨c, u, p, acc⟩
  simp only [addμ] at h
  dsimp only
  refine ⟨?_, List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  cases c <;> simp_all

private theorem addStep_fix (s) (h : addμ s = 0) : addStep s = s := by
  obtain ⟨h1, h2, h3⟩ := addμ_zero h
  rcases s with ⟨c, u, p, acc⟩
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

private theorem addStep_of_ne (s) (h : addμ s ≠ 0) : addStep s =
    (carry (s.2.1.headD false) (s.2.2.1.headD false) s.1, s.2.1.tail, s.2.2.1.tail,
      s.2.2.2 ++ [xor (xor (s.2.1.headD false) (s.2.2.1.headD false)) s.1]) := by
  rcases s with ⟨c, u, p, acc⟩
  have : (u.isEmpty && p.isEmpty && !c) = false := by
    cases u <;> cases p <;> cases c <;> simp_all [addμ]
  simp only [addStep, this, Bool.cond_false]

private theorem addStep_dec (s) (h : addμ s ≠ 0) : addμ (addStep s) < addμ s := by
  rw [addStep_of_ne s h]
  rcases s with ⟨c, u, p, acc⟩
  rcases u with _ | ⟨a, u⟩ <;> rcases p with _ | ⟨b, p⟩ <;> cases c <;> (try cases a) <;>
    (try cases b) <;> simp_all [addμ, carry] <;> omega

private theorem addStep_grow (s) :
    (bitEncode (addStep s)).length ≤ (bitEncode s).length + 3 := by
  by_cases h : addμ s = 0
  · rw [addStep_fix s h]
    omega
  rw [addStep_of_ne s h]
  rcases s with ⟨c, u, p, acc⟩
  simp only [length_encode_prod, length_bitEncode_bool, length_bitEncode_bits, List.length_append,
    List.length_tail, List.length_singleton]
  omega

private theorem addμ_le (s) : addμ s ≤ (bitEncode s).length := by
  rcases s with ⟨c, u, p, acc⟩
  simp only [addμ, length_encode_prod, length_bitEncode_bool, length_bitEncode_bits]
  cases c <;> simp <;> omega

private theorem addStep_iterate (s : Bool × List Bool × List Bool × List Bool) :
    addStep^[addμ s] s = (false, [], [], s.2.2.2 ++ addB s.1 s.2.1 s.2.2.1) := by
  induction h : addμ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s with ⟨c, u, p, acc⟩
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨h1, h2, h3⟩ := addμ_zero h
      simp only at h1 h2 h3
      subst h1 h2 h3
      simp [addB, incB]
    · have hne : addμ (c, u, p, acc) ≠ 0 := by omega
      have hd := addStep_dec _ hne
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, Function.iterate_succ_apply,
        iterate_eq_of_measure_le addμ addStep_fix addStep_dec _
          (show addμ (addStep (c, u, p, acc)) ≤ k by omega),
        ih _ (by omega) _ rfl, addStep_of_ne _ hne]
      simp only [List.append_assoc, List.singleton_append, Prod.mk.injEq, true_and]
      congr 1
      cases p with
      | cons b p => simp [addB]
      | nil =>
        cases u with
        | cons a u =>
          simp only [addB, incB, List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil,
            Bool.xor_false, carry, Bool.and_false, Bool.false_or]
          congr 2
          cases a <;> cases c <;> rfl
        | nil =>
          have hc : c = true := by cases c <;> simp_all [addμ]
          subst hc
          rfl

private theorem isPolyTime_addNat : IsPolyTime fun q : ℕ × ℕ => q.1 + q.2 := by
  have hstep : IsPolyTime addStep := by unfold addStep carry; fun_prop
  have hloop := isPolyTime_iterate_measure_const hstep addμ 3 addStep_fix addStep_dec addμ_le
    addStep_grow
  have hinit : IsPolyTime fun q : ℕ × ℕ =>
      ((false, encodeNat q.1, encodeNat q.2, []) : Bool × List Bool × List Bool × List Bool) := by
    fun_prop
  refine isPolyTime_of_encodeNat
    (isPolyTime_fun_snd (isPolyTime_fun_snd (isPolyTime_fun_snd (hinit.comp hloop))))
    (fun q => ?_)
  simp only [Function.comp_apply, addStep_iterate, List.nil_append, addB_encodeNat]
  rfl

section fun_arith

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

@[fun_prop]
theorem isPolyTime_fun_add {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a + g a :=
  (isPolyTime_fun_pair hf hg).comp isPolyTime_addNat

end fun_arith

/-! ### Comparison -/

/-- One step of comparison on (result, bits, bits). -/
private def ltStep (s : Bool × List Bool × List Bool) : Bool × List Bool × List Bool :=
  cond (s.2.1.isEmpty && s.2.2.isEmpty) s
    (cond (s.2.1.headD false == s.2.2.headD false) s.1 (s.2.2.headD false), s.2.1.tail, s.2.2.tail)

private def ltμ (s : Bool × List Bool × List Bool) : ℕ := s.2.1.length + s.2.2.length

private theorem ltStep_fix (s) (h : ltμ s = 0) : ltStep s = s := by
  rcases s with ⟨r, u, p⟩
  simp only [ltμ] at h
  rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0),
    List.eq_nil_of_length_eq_zero (by omega : p.length = 0)]
  rfl

private theorem ltStep_of_ne (s) (h : ltμ s ≠ 0) : ltStep s =
    (cond (s.2.1.headD false == s.2.2.headD false) s.1 (s.2.2.headD false), s.2.1.tail,
      s.2.2.tail) := by
  rcases s with ⟨r, u, p⟩
  have : (u.isEmpty && p.isEmpty) = false := by cases u <;> cases p <;> simp_all [ltμ]
  simp only [ltStep, this, Bool.cond_false]

private theorem ltStep_dec (s) (h : ltμ s ≠ 0) : ltμ (ltStep s) < ltμ s := by
  rw [ltStep_of_ne s h]
  rcases s with ⟨r, u, p⟩
  cases u <;> cases p <;> simp_all [ltμ]
  omega

private theorem ltStep_grow (s) : (bitEncode (ltStep s)).length ≤ (bitEncode s).length + 0 := by
  by_cases h : ltμ s = 0
  · rw [ltStep_fix s h]
    omega
  rw [ltStep_of_ne s h]
  rcases s with ⟨r, u, p⟩
  simp only [length_encode_prod, length_bitEncode_bool, length_bitEncode_bits, List.length_tail]
  omega

private theorem ltμ_le (s) : ltμ s ≤ (bitEncode s).length := by
  rcases s with ⟨r, u, p⟩
  simp only [ltμ, length_encode_prod, length_bitEncode_bool, length_bitEncode_bits]
  omega

private theorem bitsVal_eq_tail (u : List Bool) :
    TM2Recursive.bitsVal u = 2 * TM2Recursive.bitsVal u.tail + (u.headD false).toNat := by
  cases u with
  | nil => rfl
  | cons a u => cases a <;> rfl

private theorem ltStep_iterate (s : Bool × List Bool × List Bool) :
    (ltStep^[ltμ s] s).1 =
      if TM2Recursive.bitsVal s.2.1 = TM2Recursive.bitsVal s.2.2 then s.1
      else decide (TM2Recursive.bitsVal s.2.1 < TM2Recursive.bitsVal s.2.2) := by
  induction h : ltμ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s with ⟨r, u, p⟩
    by_cases h0 : n = 0
    · subst h0
      simp only [ltμ] at h
      rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : p.length = 0)]
      simp
    · have hne : ltμ (r, u, p) ≠ 0 := by omega
      have hd := ltStep_dec _ hne
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, Function.iterate_succ_apply,
        iterate_eq_of_measure_le ltμ ltStep_fix ltStep_dec _
          (show ltμ (ltStep (r, u, p)) ≤ k by omega),
        ih _ (by omega) _ rfl, ltStep_of_ne _ hne]
      simp only
      rw [bitsVal_eq_tail u, bitsVal_eq_tail p]
      generalize TM2Recursive.bitsVal u.tail = A
      generalize TM2Recursive.bitsVal p.tail = B
      cases u.headD false <;> cases p.headD false <;> cases r <;>
        (by_cases h1 : A = B <;> by_cases h2 : A < B <;> simp [h1, h2] <;> omega)

private theorem isPolyTime_ltNat : IsPolyTime fun q : ℕ × ℕ => decide (q.1 < q.2) := by
  have hstep : IsPolyTime ltStep := by unfold ltStep; fun_prop
  have hloop := isPolyTime_iterate_measure_const hstep ltμ 0 ltStep_fix ltStep_dec ltμ_le
    ltStep_grow
  have hinit : IsPolyTime fun q : ℕ × ℕ =>
      ((false, encodeNat q.1, encodeNat q.2) : Bool × List Bool × List Bool) := by
    fun_prop
  refine isPolyTime_congr (isPolyTime_fun_fst (hinit.comp hloop)) (fun q => ?_)
  simp only [Function.comp_apply, ltStep_iterate, TM2Recursive.bitsVal_encodeNat]
  split_ifs with h <;> simp [h]

section fun_cmp

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

@[fun_prop]
theorem isPolyTime_fun_lt {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a < g a) :=
  (isPolyTime_fun_pair hf hg).comp isPolyTime_ltNat

@[fun_prop]
theorem isPolyTime_fun_le {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a ≤ g a) :=
  isPolyTime_congr (isPolyTime_fun_not (isPolyTime_fun_lt hg hf))
    (fun a => by
      by_cases h : f a ≤ g a <;> simp [h]
      omega)

@[fun_prop]
theorem isPolyTime_fun_eq {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a = g a) :=
  isPolyTime_congr (isPolyTime_fun_and (isPolyTime_fun_le hf hg) (isPolyTime_fun_le hg hf))
    (fun a => by simp [Nat.le_antisymm_iff])

@[fun_prop]
theorem isPolyTime_fun_toNat {b : α → Bool} (hb : IsPolyTime b) :
    IsPolyTime fun a => (b a).toNat :=
  isPolyTime_congr (isPolyTime_fun_cond hb (isPolyTime_fun_const 1) (isPolyTime_fun_const 0))
    (fun a => by cases b a <;> rfl)

end fun_cmp

/-! ### Multiplication -/

/-- One step of shift-and-add multiplication on (multiplier bits, multiplicand, accumulator). -/
private def mulStep (s : List Bool × ℕ × ℕ) : List Bool × ℕ × ℕ :=
  cond s.1.isEmpty s (s.1.tail, s.2.1 + s.2.1, cond (s.1.headD false) (s.2.2 + s.2.1) s.2.2)

private theorem bitsVal_lt_two_pow (l : List Bool) :
    TM2Recursive.bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [TM2Recursive.bitsVal]
  | cons a l ih =>
    have e : TM2Recursive.bitsVal (a :: l) = 2 * TM2Recursive.bitsVal l + cond a 1 0 := rfl
    rw [e, List.length_cons, pow_succ]
    cases a <;> simp <;> omega

private theorem mulStep_iterate (i : ℕ) : ∀ (u : List Bool) (b t : ℕ), i ≤ u.length →
    mulStep^[i] (u, b, t) = (u.drop i, b * 2 ^ i, t + b * TM2Recursive.bitsVal (u.take i)) := by
  induction i with
  | zero => intro u b t _; simp [TM2Recursive.bitsVal]
  | succ i ih =>
    intro u b t hi
    cases u with
    | nil => simp at hi
    | cons a u =>
      rw [Function.iterate_succ_apply]
      simp only [mulStep, List.isEmpty_cons, Bool.cond_false, List.tail_cons, List.headD_cons]
      rw [ih u _ _ (by simpa using hi)]
      simp only [List.drop_succ_cons, List.take_succ_cons, Prod.mk.injEq, true_and]
      have e : TM2Recursive.bitsVal (a :: u.take i) =
          2 * TM2Recursive.bitsVal (u.take i) + cond a 1 0 := rfl
      rw [e]
      constructor
      · ring
      · cases a <;> simp <;> ring

private theorem isPolyTime_mulNat : IsPolyTime fun q : ℕ × ℕ => q.1 * q.2 := by
  have hstep : IsPolyTime mulStep := by unfold mulStep; fun_prop
  have hloop := isPolyTime_iterate_measure hstep (fun s => s.1.length)
    (Polynomial.C 3 * Polynomial.X)
    (fun s h => by
      rcases s with ⟨u, b, t⟩
      simp only at h
      rw [List.eq_nil_of_length_eq_zero h]
      rfl)
    (fun s h => by
      rcases s with ⟨u, b, t⟩
      cases u <;> simp_all [mulStep])
    (fun s => by
      rcases s with ⟨u, b, t⟩
      simp only [length_encode_prod, length_bitEncode_bits, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun s i hi => by
      rcases s with ⟨u, b, t⟩
      simp only at hi
      rw [mulStep_iterate i u b t hi]
      simp only [length_encode_prod, length_bitEncode_bits, length_bitEncode_nat,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, List.length_drop]
      have hb := lt_two_pow_length_encodeNat b
      have ht := lt_two_pow_length_encodeNat t
      have hv := bitsVal_lt_two_pow (u.take i)
      have hti : (u.take i).length ≤ i := by simp
      set sb := (encodeNat b).length
      set st := (encodeNat t).length
      have h1 : (encodeNat (b * 2 ^ i)).length ≤ sb + i := by
        apply length_encodeNat_le_of_lt
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
      have h2 : (encodeNat (t + b * TM2Recursive.bitsVal (u.take i))).length ≤
          st + sb + i + 1 := by
        apply length_encodeNat_le_of_lt
        have hv' : TM2Recursive.bitsVal (u.take i) < 2 ^ i :=
          lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hti)
        have e1 : t < 2 ^ (st + sb + i) :=
          lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))
        have e2 : b * TM2Recursive.bitsVal (u.take i) < 2 ^ (st + sb + i) := by
          calc b * TM2Recursive.bitsVal (u.take i) < 2 ^ sb * 2 ^ i :=
                Nat.mul_lt_mul'' hb hv'
            _ = 2 ^ (sb + i) := (pow_add _ _ _).symm
            _ ≤ 2 ^ (st + sb + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]
        omega
      omega)
  have hinit : IsPolyTime fun q : ℕ × ℕ => ((encodeNat q.1, q.2, 0) : List Bool × ℕ × ℕ) := by
    fun_prop
  refine isPolyTime_congr (isPolyTime_fun_snd (isPolyTime_fun_snd (hinit.comp hloop)))
    (fun q => ?_)
  simp only [Function.comp_apply]
  rw [mulStep_iterate _ _ _ _ le_rfl, List.take_length, TM2Recursive.bitsVal_encodeNat]
  ring

section fun_mul

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

@[fun_prop]
theorem isPolyTime_fun_mul {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a * g a :=
  (isPolyTime_fun_pair hf hg).comp isPolyTime_mulNat

@[fun_prop]
theorem isPolyTime_fun_pow {f : α → ℕ} (hf : IsPolyTime f) (d : ℕ) :
    IsPolyTime fun a => f a ^ d := by
  induction d with
  | zero => simpa using isPolyTime_fun_const (α := α) 1
  | succ d ih => simpa [pow_succ] using isPolyTime_fun_mul ih hf

private theorem pair_eq_cond (a b : ℕ) :
    Nat.pair a b = cond (decide (a < b)) (b * b + a) (a * a + a + b) := by
  unfold Nat.pair
  by_cases h : a < b <;> simp [h]

@[fun_prop]
theorem isPolyTime_fun_natPair {f g : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => Nat.pair (f a) (g a) := by
  simp only [pair_eq_cond]
  fun_prop

end fun_mul

/-! ### Length, indexing and ranges -/

section lists

variable {α β : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  [BitstringEncoding β] [Inhabited β] [PolyDecode β]

omit [BitstringEncoding α] [Inhabited α] [PolyDecode α] [BitstringEncoding β] [Inhabited β]
  [PolyDecode β] in
private theorem foldl_succ (l : List β) (k : ℕ) :
    l.foldl (fun t _ => t + 1) k = k + l.length := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.length_cons]; omega

/-- **Lengths are polynomial-time.** If `f` is polynomial-time, so is `a ↦ (f a).length`, as a
binary number. -/
@[fun_prop]
theorem isPolyTime_fun_length {f : α → List β} (hf : IsPolyTime f) :
    IsPolyTime fun a => (f a).length := by
  obtain ⟨q, hq⟩ := PolyDecode.length_bound hf
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => (0 : ℕ))
    (step := fun _ t _ => t + 1) hf (isPolyTime_fun_const 0) (by fun_prop) q (fun a k => ?_))
    (fun a => by simp only [foldl_succ, Nat.zero_add])
  rw [foldl_succ, Nat.zero_add, length_bitEncode_nat, List.length_take]
  have h1 := length_encodeNat_le_self (min k (f a).length)
  have h2 := length_le_encode_list (f a)
  have h3 := hq a
  omega

/-- One step of indexing a bit list: on (counter $k$, result $r$) and a bit $b$, increment $k$
and replace $r$ by $b$ when $k = p$. -/
private def getStep (p : ℕ) (t : ℕ × Bool) (b : Bool) : ℕ × Bool :=
  (t.1 + 1, cond (decide (t.1 = p)) b t.2)

private theorem getStep_foldl (p : ℕ) (l : List Bool) (k : ℕ) (r : Bool) :
    l.foldl (getStep p) (k, r) =
      (k + l.length, if k ≤ p ∧ p < k + l.length then l.getD (p - k) false else r) := by
  induction l generalizing k r with
  | nil => simp; omega
  | cons a l ih =>
    rw [List.foldl_cons]
    have e : getStep p (k, r) a = (k + 1, cond (decide (k = p)) a r) := rfl
    rw [e, ih]
    simp only [List.length_cons, Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    by_cases hk : k = p
    · subst hk
      simp
    · simp only [hk, decide_false, Bool.cond_false]
      by_cases h : k + 1 ≤ p ∧ p < k + 1 + l.length
      · rw [ite_eq_left h, ite_eq_left (by omega)]
        obtain ⟨j, hj⟩ : ∃ j, p - k = j + 1 := ⟨p - k - 1, by omega⟩
        rw [hj, show p - (k + 1) = j by omega]
        simp
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **Indexing a bit list is polynomial-time.** If `f` and `g` are polynomial-time, so is
`a ↦ (f a).getD (g a) false`, with the index in binary. -/
@[fun_prop]
theorem isPolyTime_fun_getD {f : α → List Bool} {g : α → ℕ} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun a => (f a).getD (g a) false := by
  obtain ⟨q, hq⟩ := PolyDecode.length_bound hf
  have hs : IsPolyTime fun x : α × (ℕ × Bool) × Bool => getStep (g x.1) x.2.1 x.2.2 := by
    unfold getStep; fun_prop
  refine isPolyTime_congr (isPolyTime_fun_snd (isPolyTime_foldl (init := fun _ => (0, false))
    (step := fun a => getStep (g a)) hf (isPolyTime_fun_const _) hs (2 * q + 2)
    (fun a k => ?_))) (fun a => ?_)
  · rw [getStep_foldl]
    have h1 := length_encodeNat_le_self (0 + ((f a).take k).length)
    have h2 := length_le_encode_list (f a)
    have h3 := hq a
    simp only [length_encode_prod, length_bitEncode_nat, length_bitEncode_bool,
      List.length_take, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at h1 ⊢
    omega
  · simp only [getStep_foldl, Nat.zero_add, zero_le, true_and, Nat.sub_zero]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]

/-- One step of building a range: on (list, counter $k$), append $k$ and increment it when
$k < n$. -/
private def rangeStep (n : ℕ) (t : List ℕ × ℕ) (_ : Bool) : List ℕ × ℕ :=
  cond (decide (t.2 < n)) (t.1 ++ [t.2], t.2 + 1) t

private theorem rangeStep_foldl (n : ℕ) (w : List Bool) (k : ℕ) (t : List ℕ) :
    w.foldl (rangeStep n) (t, k) =
      (t ++ List.range' k (min w.length (n - k)), k + min w.length (n - k)) := by
  induction w generalizing k t with
  | nil => simp
  | cons a w ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases h : k < n
    · have : rangeStep n (t, k) a = (t ++ [k], k + 1) := by simp [rangeStep, h]
      rw [this, ih (k + 1) _]
      have e : min (w.length + 1) (n - k) = min w.length (n - (k + 1)) + 1 := by omega
      rw [e, List.range'_succ]
      simp only [List.append_assoc, List.singleton_append, Prod.mk.injEq, true_and]
      omega
    · have : rangeStep n (t, k) a = (t, k) := by simp [rangeStep, h]
      rw [this, ih k _]
      have e1 : min w.length (n - k) = 0 := by omega
      have e2 : min (w.length + 1) (n - k) = 0 := by omega
      rw [e1, e2]

/-- **Ranges of polynomially bounded numbers are polynomial-time.** If $n$ is polynomial-time and
$n(a) \le q(|a|)$ for a polynomial $q$, then $a \mapsto [0, 1, \dots, n(a) - 1]$ is
polynomial-time. -/
theorem isPolyTime_range_of_le {n : α → ℕ} (hn : IsPolyTime n) (q : Polynomial ℕ)
    (hq : ∀ a, n a ≤ q.eval (bitEncode a).length) : IsPolyTime fun a => List.range (n a) := by
  have hbud : IsPolyTime fun a : α => List.replicate (q.eval (bitEncode a).length) false :=
    IsPolyTime.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := α))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize q)
  have hs : IsPolyTime fun x : α × (List ℕ × ℕ) × Bool => rangeStep (n x.1) x.2.1 x.2.2 := by
    unfold rangeStep; fun_prop
  refine isPolyTime_congr (isPolyTime_fun_fst (isPolyTime_foldl (init := fun _ => ([], 0))
    (step := fun a => rangeStep (n a)) hbud (isPolyTime_fun_const _) hs
    (2 * (q * (2 * q + 1)) + q + 1) (fun a k => ?_))) (fun a => ?_)
  · rw [rangeStep_foldl]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    set Q := q.eval (bitEncode a).length
    set m := min ((List.replicate Q false).take k).length (n a - 0)
    have hmQ : m ≤ Q := by simp only [m, List.length_take, List.length_replicate]; omega
    have hl := length_encode_list_le (List.range' 0 m) Q (fun x hx => by
      simp only [List.mem_range'_1] at hx
      rw [length_bitEncode_nat]
      have := length_encodeNat_le_self x
      omega)
    have hc := length_encodeNat_le_self m
    simp only [List.length_range'] at hl
    simp only [List.nil_append, Nat.zero_add, length_encode_prod, length_bitEncode_nat]
    have : m * (2 * Q + 1) ≤ Q * (2 * Q + 1) := Nat.mul_le_mul_right _ hmQ
    omega
  · simp only [rangeStep_foldl, List.nil_append, List.length_replicate, Nat.sub_zero]
    rw [show min (q.eval (bitEncode a).length) (n a) = n a by have := hq a; omega,
      List.range_eq_range']

end lists

end Cslib.Complexity.PolynomialEncoding
