/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
public import CSLibExt.Complexity.Stockmeyer.Witness
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit

/-!
# Polynomial-time closure lemmas for the approximate counter

Polynomial evaluation, ranges of polynomially bounded length, powers of two with a polynomially
bounded exponent and equality of bit lists are polynomial-time, and so are the hash-bit and
witness-list tests of the approximate counter.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.Stockmeyer

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

attribute [local fun_prop] isPolyTime_all isPolyTime_zip

section closure

variable {α β : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] [BitstringEncoding β]

/-- **Evaluating a fixed polynomial is polynomial-time.** -/
@[fun_prop]
theorem isPolyTime_fun_polyEval (P : Polynomial ℕ) {g : α → ℕ} (hg : IsPolyTime g) :
    IsPolyTime fun a => P.eval (g a) := by
  induction P using Polynomial.induction_on with
  | C c => simpa using isPolyTime_fun_const (α := α) c
  | add p q hp hq => simpa [Polynomial.eval_add] using isPolyTime_fun_add hp hq
  | monomial n c _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact isPolyTime_fun_mul (isPolyTime_fun_const c) (isPolyTime_fun_pow hg (n + 1))

/-- **Ranges bounded by a polynomial in a list length.** If $n(a) \le P(|f(a)|)$ for a
polynomial-time list map $f$, then $a \mapsto [0, \dots, n(a) - 1]$ is polynomial-time. -/
theorem isPolyTime_range_of_le_length {n : α → ℕ} (hn : IsPolyTime n) {f : α → List β}
    (hf : IsPolyTime f) (P : Polynomial ℕ) (h : ∀ a, n a ≤ P.eval (f a).length) :
    IsPolyTime fun a => List.range (n a) := by
  obtain ⟨q, hq⟩ := PolyDecode.length_bound hf
  refine isPolyTime_range_of_le hn (P.comp q) (fun a => ?_)
  rw [Polynomial.eval_comp]
  exact (h a).trans (TM2Composition.eval_mono P ((length_le_encode_list (f a)).trans (hq a)))

/-- **Powers of two with a bounded exponent.** If $k(a) \le P(|f(a)|)$ for a polynomial-time list
map $f$, then $a \mapsto 2^{k(a)}$ is polynomial-time. -/
theorem isPolyTime_fun_two_pow {k : α → ℕ} (hk : IsPolyTime k) {f : α → List β}
    (hf : IsPolyTime f) (P : Polynomial ℕ) (h : ∀ a, k a ≤ P.eval (f a).length) :
    IsPolyTime fun a => 2 ^ k a := by
  have hr := isPolyTime_range_of_le_length hk hf P h
  have hg : IsPolyTime fun a => (List.range (k a)).map (fun _ => false) ++ [true] := by
    fun_prop
  refine isPolyTime_of_encodeNat hg (fun a => ?_)
  rw [Cslib.Complexity.Karp.Emit3.encodeNat_two_pow, List.map_const', List.length_range]

private theorem eq_iff_zip (u v : List Bool) :
    u = v ↔ u.length = v.length ∧ ∀ q ∈ u.zip v, q.1 = q.2 := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons b u ih =>
    cases v with
    | nil => simp
    | cons c v =>
      simp [ih]
      tauto

/-- **Equality of bit lists is polynomial-time.** -/
@[fun_prop]
theorem isPolyTime_fun_bitsEq {f g : α → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a = g a) := by
  have hz : IsPolyTime fun a => (f a).zip (g a) := isPolyTime_zip hf hg
  have hall : IsPolyTime fun a => ((f a).zip (g a)).all fun q => q.1 == q.2 :=
    isPolyTime_all hz (p := fun _ q => q.1 == q.2) (by fun_prop)
  have h := isPolyTime_fun_and
    (isPolyTime_fun_eq (isPolyTime_fun_length hf) (isPolyTime_fun_length hg)) hall
  refine isPolyTime_congr h (fun a => ?_)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  exact (eq_iff_zip _ _).symm

/-- **Hash bits are polynomial-time.** The hash bit of a bit list $w$, with $m = |w|$, for the hash
read from a bit list $r$. -/
theorem isPolyTime_hashBitL {rl w : α → List Bool} {i : α → ℕ} (hrl : IsPolyTime rl)
    (hw : IsPolyTime w) (hi : IsPolyTime i) :
    IsPolyTime fun a => hashBitL (w a).length (rl a) (w a) (i a) := by
  unfold hashBitL
  have hr : IsPolyTime fun a => List.range (w a).length :=
    isPolyTime_range_of_le_length (isPolyTime_fun_length hw) hw Polynomial.X (fun a => by simp)
  refine isPolyTime_foldl (l := fun a => List.range (w a).length)
    (init := fun a => (rl a).getD ((w a).length * (w a).length + i a) false)
    (step := fun a acc j => xor acc ((rl a).getD (i a * (w a).length + j) false &&
      (w a).getD j false)) hr (by fun_prop) (by fun_prop) 1 (fun a k => ?_)
  rw [encode_bool]
  simp

/-- **The hash test is polynomial-time.** The test that the hash bits $a < k$ of $w$ vanish, with
$m = |w|$. -/
theorem isPolyTime_rowsOk {k : α → ℕ} {rl w : α → List Bool} (hk : IsPolyTime k)
    (hrl : IsPolyTime rl) (hw : IsPolyTime w) :
    IsPolyTime fun a => rowsOk (w a).length (k a) (rl a) (w a) := by
  unfold rowsOk
  have hr : IsPolyTime fun a => List.range (w a).length :=
    isPolyTime_range_of_le_length (isPolyTime_fun_length hw) hw Polynomial.X (fun a => by simp)
  have hh := isPolyTime_hashBitL (α := α × ℕ) (rl := fun q => rl q.1) (w := fun q => w q.1)
    (i := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have hlt : IsPolyTime fun q : α × ℕ => decide (q.2 < k q.1) := by fun_prop
  exact isPolyTime_all hr
    (p := fun a j => !decide (j < k a) || !hashBitL (w a).length (rl a) (w a) j)
    (isPolyTime_fun_bor (isPolyTime_fun_not hlt) (isPolyTime_fun_not hh))

private theorem witnessOk_eq (R : List Bool × List Bool → Bool) (x rl : List Bool) (m k : ℕ)
    (ws : List (List Bool)) (w : List Bool) :
    witnessOk R x rl m k ws w = (decide (w.length = m) && R (x, w) &&
      rowsOk w.length k rl w && decide ((ws.filter fun v => decide (v = w)).length = 1)) := by
  unfold witnessOk
  by_cases h : w.length = m
  · rw [h]
  · simp [h]

/-- **The witness-list test is polynomial-time.** -/
theorem isPolyTime_listOk {R : List Bool × List Bool → Bool} (hR : IsPolyTime R)
    {x rl : α → List Bool} {m k j : α → ℕ} {ws : α → List (List Bool)} (hx : IsPolyTime x)
    (hrl : IsPolyTime rl) (hm : IsPolyTime m) (hk : IsPolyTime k) (hj : IsPolyTime j)
    (hws : IsPolyTime ws) :
    IsPolyTime fun a => listOk R (x a) (rl a) (m a) (k a) (j a) (ws a) := by
  unfold listOk
  have hrows := isPolyTime_rowsOk (α := α × List Bool) (k := fun q => k q.1)
    (rl := fun q => rl q.1) (w := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have hwit : IsPolyTime fun q : α × List Bool =>
      decide (q.2.length = m q.1) && R (x q.1, q.2) && rowsOk q.2.length (k q.1) (rl q.1) q.2 &&
        decide (((ws q.1).filter fun v => decide (v = q.2)).length = 1) := by
    have h1 : IsPolyTime fun q : α × List Bool => decide (q.2.length = m q.1) := by fun_prop
    have h2 : IsPolyTime fun q : α × List Bool => R (x q.1, q.2) := by fun_prop
    have h4 : IsPolyTime fun q : α × List Bool =>
        decide (((ws q.1).filter fun v => decide (v = q.2)).length = 1) := by fun_prop
    exact isPolyTime_fun_and (isPolyTime_fun_and (isPolyTime_fun_and h1 h2) hrows) h4
  have hall : IsPolyTime fun a => (ws a).all fun w =>
      witnessOk R (x a) (rl a) (m a) (k a) (ws a) w :=
    isPolyTime_congr (isPolyTime_all (p := fun a w => decide (w.length = m a) && R (x a, w) &&
        rowsOk w.length (k a) (rl a) w &&
          decide (((ws a).filter fun v => decide (v = w)).length = 1)) hws hwit)
      (fun a => by simp only [witnessOk_eq])
  exact isPolyTime_fun_and (by fun_prop) hall

end closure

end MetaMathlibExt.Complexity.Stockmeyer
