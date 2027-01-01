/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.InputCheck
public import CSLibExt.Computability.Complexity.USTCON.Program.Labels

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# The dart graph as terms

Terms of `Cslib.Complexity.LogReg.Tm` for the dart graph of an instance
(`Cslib.Complexity.USTCON.dartStep`): dart `k` is end `k mod 2` of edge `⌊k / 2⌋`, its value is
the numeral in the span `endpointSpan x ⌊k / 2⌋ (k mod 2 ≠ 0)`, and the tests on darts compare
spans bit by bit. On a decodable input these terms compute the functions of
`Cslib.Complexity.USTCON.Spec` on the decoded instance.

## Main definitions

* `firstDartT : Tm 0`: `Encodable.encode (firstDart n E s)`.
* `dartStepT d : Fin 2 → Tm 2`: the dart and the label number after one step of the dart graph
  with labels `Fin d × Fin d`, from a dart and a label number.
* `targetT : Tm 1`: whether a dart is valid and has value `t`.

## Main results

* `eval_firstDartT`, `eval_dartStepT_zero`, `eval_dartStepT_one`, `eval_targetT`.
* The bounds `bounded_firstDartT`, `bounded_dartStepT`, `bounded_targetT` under
  `32 * (x.length + 1) ≤ B`, the last two at darts below `2 * edgeCount x`; `bounded_dartStepT`
  also needs `2 ≤ d`, `d * d ≤ B` and a label number below `d * d`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Cslib.Complexity.LogReg

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan Tm
open Encodable (encode)

variable {B : ℕ} {x : List Bool}

/-! ### Closed terms in any context -/

/-! ### Darts at the level of positions -/

/-- **The value span of a dart.** The span of the numeral at dart `k`: end `k mod 2` of edge
`⌊k / 2⌋`. -/
def dartSpan (x : List Bool) (k : ℕ) : Span := endpointSpan x (k / 2) (decide (k % 2 ≠ 0))

/-- **Valid darts, by positions.** `k < 2 · edgeCount x` and both endpoint numerals of edge
`⌊k / 2⌋` are below the vertex count numeral. -/
def posValid (x : List Bool) (k : ℕ) : Bool :=
  decide (k < 2 * edgeCount x) && fieldLt x (endpointSpan x (k / 2) false) (vertexCountSpan x) &&
    fieldLt x (endpointSpan x (k / 2) true) (vertexCountSpan x)

/-- **Darts of the same class, by positions.** Dart `j` is valid and its numeral equals that of
dart `k`. -/
def posSame (x : List Bool) (k j : ℕ) : Bool :=
  posValid x j && fieldEq x (dartSpan x j) (dartSpan x k)

/-- **Darts of a given numeral, by positions.** Dart `k` is valid and its numeral equals the
numeral in the span `g`. -/
def posValue (x : List Bool) (g : Span) (k : ℕ) : Bool :=
  posValid x k && fieldEq x (dartSpan x k) g

section Decoded

variable {n s t : ℕ} {E : List (ℕ × ℕ)}
  (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t))
include h

theorem posValid_eq (k : ℕ) : posValid x k = dartValid n E k := by
  have hc := edgeCount_eq_of_bitDecode h
  rw [Bool.eq_iff_iff]
  by_cases hk : k < 2 * E.length
  · have hj : k / 2 < E.length := by omega
    have h1 := fieldLt_slotSpan_iff h (r₁ := .endpoint (k / 2) false) (r₂ := .vertexCount) hj
      trivial
    have h2 := fieldLt_slotSpan_iff h (r₁ := .endpoint (k / 2) true) (r₂ := .vertexCount) hj
      trivial
    simp only [slotSpan, Slot.val, Bool.false_eq_true, ↓reduceIte] at h1 h2
    simp only [posValid, dartValid, dartEdge, Bool.and_eq_true, decide_eq_true_iff, hc, h1, h2]
    simp
  · simp only [posValid, dartValid, Bool.and_eq_true, decide_eq_true_iff, hc]
    constructor <;> intro hh <;> exact absurd hh.1.1 hk

theorem fieldVal_dartSpan {k : ℕ} (hk : k < 2 * E.length) :
    fieldVal x (dartSpan x k) = dartValue E k := by
  have hj : k / 2 < E.length := by omega
  have e : fieldVal x (dartSpan x k) =
      Slot.val (n, E, s, t) (.endpoint (k / 2) (decide (k % 2 ≠ 0))) :=
    fieldVal_slotSpan h (r := .endpoint (k / 2) (decide (k % 2 ≠ 0))) hj
  rw [e]
  by_cases hp : k % 2 = 0 <;> simp [Slot.val, dartValue, dartEdge, hp]

theorem posSame_eq {k : ℕ} (hk : k < 2 * E.length) (j : ℕ) :
    posSame x k j = sameClass n E k j := by
  rw [posSame, sameClass, posValid_eq h]
  by_cases hj : dartValid n E j = true
  · have hj' := (dartValid_eq_true.1 hj).1
    rw [hj, Bool.true_and, Bool.true_and, Bool.eq_iff_iff, fieldEq_iff,
      fieldVal_dartSpan h hj', fieldVal_dartSpan h hk, beq_iff_eq]
  · simp [hj]

theorem posValue_eq {g : Span} {v : ℕ} (hg : fieldVal x g = v) (k : ℕ) :
    posValue x g k = (dartValid n E k && dartValue E k == v) := by
  rw [posValue, posValid_eq h]
  by_cases hk : dartValid n E k = true
  · have hk' := (dartValid_eq_true.1 hk).1
    rw [hk, Bool.true_and, Bool.true_and, Bool.eq_iff_iff, fieldEq_iff,
      fieldVal_dartSpan h hk', hg, beq_iff_eq]
  · simp [hk]

end Decoded

/-! ### Darts as terms -/

/-- **Parity of a term.** -/
def parityT {n : ℕ} (k : Tm n) : Tm n := sub k (add (half k) (half k))

@[simp] theorem eval_parityT {n : ℕ} (k : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (parityT k) x env = eval k x env % 2 := by
  simp only [parityT, eval_sub, eval_add, eval_half]; omega

theorem bounded_parityT {n : ℕ} {k : Tm n} {env : Fin n → ℕ} (hk : Bounded B x k env) :
    Bounded B x (parityT k) env := by
  have := eval_lt hk
  simp only [parityT, bounded_sub, bounded_add, bounded_half, eval_half]
  exact ⟨hk, hk, hk, by omega⟩

/-- **The value span of a dart, as terms.** -/
def dartSpanT {n : ℕ} (k : Tm n) : Fin 3 → Tm n := endpointT (half k) (parityT k)

theorem evalSpan_dartSpanT {n : ℕ} (k : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    evalSpan (dartSpanT k) x env = dartSpan x (eval k x env) := by
  rw [dartSpanT, evalSpan_endpointT, eval_half, eval_parityT]; rfl

/-- **The edge count in any context.** -/
def ecT {n : ℕ} : Tm n := Tm.closed edgeCountT

@[simp] theorem eval_ecT {n : ℕ} (x : List Bool) (env : Fin n → ℕ) :
    eval (ecT : Tm n) x env = edgeCount x := by
  rw [ecT, Tm.eval_closed, eval_edgeCountT]

/-- **Valid darts as a term.** `(posValid x k).toNat` for the dart `k`. -/
def validAt {n : ℕ} (k : Tm n) : Tm n :=
  andAt (andAt (ltb k (add ecT ecT)) (fieldLtAt (endpointT (half k) (const 0)) vertexCountSpanT))
    (fieldLtAt (endpointT (half k) (const 1)) vertexCountSpanT)

theorem eval_validAt {n : ℕ} (k : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (validAt k) x env = (posValid x (eval k x env)).toNat := by
  refine eval_andAt (eval_andAt ?_ ?_) ?_
  · rw [eval_ltb_bool, eval_add, eval_ecT, two_mul]
  · rw [eval_fieldLtAt, evalSpan_endpointT, evalSpan_vertexCountSpanT, eval_half, eval_const]
    rfl
  · rw [eval_fieldLtAt, evalSpan_endpointT, evalSpan_vertexCountSpanT, eval_half, eval_const]
    rfl

/-- **Darts of a given numeral as a term.** `(posValue x g k).toNat` for the dart `k` and the
span of terms `g`. -/
def valueAt {n : ℕ} (k : Tm n) (g : Fin 3 → Tm n) : Tm n :=
  andAt (validAt k) (fieldEqAt (dartSpanT k) g)

theorem eval_valueAt {n : ℕ} (k : Tm n) (g : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (valueAt k g) x env = (posValue x (evalSpan g x env) (eval k x env)).toNat :=
  eval_andAt (eval_validAt k x env) (by rw [eval_fieldEqAt, evalSpan_dartSpanT])

/-! ### Bounds of dart terms -/

theorem stride_endpointSpan_le (j : ℕ) (side : Bool) : (endpointSpan x j side).stride ≤ 8 := by
  rw [stride_endpointSpan]; split <;> omega

theorem stride_dartSpan_le (k : ℕ) : (dartSpan x k).stride ≤ 8 := stride_endpointSpan_le _ _

section DartBounds

variable {n : ℕ} {env : Fin n → ℕ} (hB : 32 * (x.length + 1) ≤ B)
include hB

theorem bounded_ecT : Bounded B x (ecT : Tm n) env :=
  (Tm.bounded_closed _ _ _).2 (bounded_edgeCountT hB)

theorem bounded_validAt {k : Tm n} (hk : Bounded B x k env) : Bounded B x (validAt k) env := by
  have hec := edgeCount_le x
  have hhalf : Bounded B x (half k) env := hk
  have hc0 : Bounded B x (const 0 : Tm n) env := by rw [bounded_const]; omega
  have hc1 : Bounded B x (const 1 : Tm n) env := by rw [bounded_const]; omega
  have hep : ∀ side : Tm n, Bounded B x side env →
      Bounded B x (fieldLtAt (endpointT (half k) side) vertexCountSpanT) env := fun side hs =>
    bounded_fieldLtAt (bounded_endpointT hB hhalf hs) (bounded_vertexCountSpanT hB)
      (by rw [evalSpan_endpointT]; exact fits_endpointSpan x _ _)
      (by rw [evalSpan_vertexCountSpanT]; exact fits_vertexCountSpan x)
      (by rw [evalSpan_endpointT]; have := stride_endpointSpan_le (x := x)
            (eval (half k) x env) (decide (eval side x env ≠ 0)); omega)
      (by rw [evalSpan_vertexCountSpanT, stride_vertexCountSpan]; omega) (by omega)
  refine bounded_andAt (bounded_andAt ?_ (hep _ hc0) (by omega)) (hep _ hc1) (by omega)
  rw [bounded_ltb, bounded_add, eval_ecT]
  exact ⟨hk, ⟨bounded_ecT hB, bounded_ecT hB, by omega⟩, by omega⟩

theorem bounded_dartSpanT {k : Tm n} (hk : Bounded B x k env) (i : Fin 3) :
    Bounded B x (dartSpanT k i) env :=
  bounded_endpointT hB (show Bounded B x (half k) env from hk) (bounded_parityT hk) i

theorem bounded_valueAt {k : Tm n} {g : Fin 3 → Tm n} (hk : Bounded B x k env)
    (hg : ∀ i, Bounded B x (g i) env) (hgf : (evalSpan g x env).Fits x)
    (hgd : (evalSpan g x env).stride < B) : Bounded B x (valueAt k g) env :=
  bounded_andAt (bounded_validAt hB hk)
    (bounded_fieldEqAt (bounded_dartSpanT hB hk) hg
      (by rw [evalSpan_dartSpanT]; exact fits_endpointSpan x _ _) hgf
      (by rw [evalSpan_dartSpanT]; have := stride_dartSpan_le (x := x) (eval k x env); omega)
      hgd (by omega)) (by omega)

end DartBounds

/-! ### The first dart and the target test -/

/-- **Test of the first-dart search.** At the dart in variable `0` (the search index):
`posValue x (sourceSpan x)`, whether it is valid with the numeral of the source. -/
def firstP : Tm (0 + 2) := valueAt (accV 0) sourceSpanT

/-- **The first dart of the source as a term.** `encode (firstDart n E s)` on a decodable
input. -/
def firstDartT : Tm 0 := findUpT firstP (const 0) (add ecT ecT)

theorem eval_firstP (env : Fin 0 → ℕ) (acc : Fin 2 → ℕ) :
    eval firstP x (Fin.append env acc) = (posValue x (sourceSpan x) (acc 0)).toNat := by
  rw [firstP, eval_valueAt, evalSpan_sourceSpanT, eval_accV]

/-- **The first dart term computes the first dart.** If `x` decodes to `i = (n, E, s, t)`, the
value is `0` when `firstDart n E s` is `none` and `c + 1` when it is `some c`. -/
theorem eval_firstDartT {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) (env : Fin 0 → ℕ) :
    eval firstDartT x env =
      match firstDart i.1 i.2.1 i.2.2.1 with
      | none => 0
      | some c => c + 1 := by
  obtain ⟨n, E, s, t⟩ := i
  have hs := (of_bitDecode_eq_some h).2.2.2.1
  have hc := edgeCount_eq_of_bitDecode h
  rw [firstDartT, eval_findUpT (p := posValue x (sourceSpan x)) (eval_firstP env), eval_const,
    eval_add, eval_ecT, hc, ← two_mul, show posValue x (sourceSpan x) = _ from
      funext (posValue_eq h hs)]
  change encode (firstDart n E s) = _
  cases firstDart n E s <;> rfl

theorem bounded_firstDartT {env : Fin 0 → ℕ} (hB : 32 * (x.length + 1) ≤ B) :
    Bounded B x firstDartT env := by
  have hec := edgeCount_le x
  have hc0 : Bounded B x (const 0 : Tm 0) env := by rw [bounded_const]; omega
  refine bounded_findUpT (p := posValue x (sourceSpan x)) (eval_firstP env) hc0 ?_ ?_ ?_
  · rw [bounded_add, eval_ecT]; exact ⟨bounded_ecT hB, bounded_ecT hB, by omega⟩
  · rw [eval_const, eval_add, eval_ecT]; omega
  · intro acc hacc
    rw [eval_const, eval_add, eval_ecT] at hacc
    exact bounded_valueAt hB (by rw [bounded_accV]; omega) (bounded_sourceSpanT hB)
      (by rw [evalSpan_sourceSpanT]; exact fits_sourceSpan x)
      (by rw [evalSpan_sourceSpanT, stride_sourceSpan]; omega)

/-- **The target test as a term.** For the dart in variable `0`: whether it is valid and its
value is `t`. -/
def targetT : Tm 1 := valueAt (var 0) targetSpanT

/-- **The target test computes the target test.** If `x` decodes to `i = (n, E, s, t)`, then for
every dart `y`, `eval targetT x ![y] = (dartValid n E y && dartValue E y == t).toNat`. -/
theorem eval_targetT {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) (y : ℕ) :
    eval targetT x ![y] = (dartValid i.1 i.2.1 y && dartValue i.2.1 y == i.2.2.2).toNat := by
  obtain ⟨n, E, s, t⟩ := i
  have ht := (of_bitDecode_eq_some h).2.2.2.2.1
  rw [targetT, eval_valueAt, evalSpan_targetSpanT, posValue_eq h ht]
  rfl

theorem bounded_targetT {y : ℕ} (hB : 32 * (x.length + 1) ≤ B) (hy : y < 2 * edgeCount x) :
    Bounded B x targetT ![y] := by
  have hec := edgeCount_le x
  exact bounded_valueAt hB (by change y < B; omega) (bounded_targetSpanT hB)
    (by rw [evalSpan_targetSpanT]; exact fits_targetSpan x)
    (by rw [evalSpan_targetSpanT, stride_targetSpan]; omega)

/-! ### One step of the dart graph -/

/-- **Test of the next and previous dart searches.** The dart in variable `2` (the search index)
is valid with the numeral of the dart in variable `0` (`posSame`). -/
def sameP : Tm (2 + 2) := valueAt (accV 0) (dartSpanT (var (Fin.castAdd 2 0)))

theorem eval_sameP (env : Fin 2 → ℕ) (acc : Fin 2 → ℕ) :
    eval sameP x (Fin.append env acc) = (posSame x (env 0) (acc 0)).toNat := by
  rw [sameP, eval_valueAt, evalSpan_dartSpanT, eval_var, Fin.append_left, eval_accV]
  rfl

/-- **The next dart of the same class, as a term.** -/
def nextT : Tm 2 :=
  findUpT sameP (add (var 0) (const 1)) (sub (add ecT ecT) (add (var 0) (const 1)))

/-- **The previous dart of the same class, as a term.** -/
def prevT : Tm 2 := findDownT sameP (var 0)

/-- **Result of a dart search.** For a search term `r` with value `encode o`: `o.getD k`, the
dart found, or the dart `k` in variable `0` if the search found none. -/
def resolveT (r : Tm 2) : Tm 2 :=
  letT r (Tm.ite (accV 0) (sub (accV 0) (const 1)) (var (Fin.castAdd 1 0)))

/-- **The partner dart, as a term.** -/
def partnerT : Tm 2 := Tm.ite (parityT (var 0)) (sub (var 0) (const 1)) (add (var 0) (const 1))

/-- **The dart after one step.** From the dart (variable `0`) and the label number (variable `1`),
the dart of one step of the dart graph: the partner for label number `0`, the next dart of the same
class for `1`, the previous one for `d`, and the dart itself otherwise or if it is
not valid. -/
def stepDartT (d : ℕ) : Tm 2 :=
  Tm.ite (validAt (var 0))
    (Tm.ite (eqAt (var 1) (const 0)) partnerT
      (Tm.ite (eqAt (var 1) (const 1)) (resolveT nextT)
        (Tm.ite (eqAt (var 1) (const d)) (resolveT prevT) (var 0))))
    (var 0)

/-- **The label number after one step.** From the dart (variable `0`) and the label number
(variable `1`), the label number of one step of the dart graph: `d` after a step to the next dart
and `1` after a step to the previous one; otherwise unchanged. -/
def stepLabelT (d : ℕ) : Tm 2 :=
  Tm.ite (validAt (var 0))
    (Tm.ite (eqAt (var 1) (const 0)) (var 1)
      (Tm.ite (eqAt (var 1) (const 1)) (Tm.ite nextT (const d) (var 1))
        (Tm.ite (eqAt (var 1) (const d)) (Tm.ite prevT (const 1) (var 1)) (var 1))))
    (var 1)

/-- **One step of the dart graph as terms.** From the dart `k` (variable `0`) and the label
number `l.1 d + l.2` (variable `1`): the dart (`0`) and the label number (`1`) of
`dartStep n E (lab0 hd) (lab1 hd) k l`. -/
def dartStepT (d : ℕ) : Fin 2 → Tm 2 := ![stepDartT d, stepLabelT d]

theorem eval_nextT_raw (k L : ℕ) :
    eval nextT x ![k, L] =
      encode (findUp (posSame x k) (k + 1) (edgeCount x + edgeCount x - (k + 1))) := by
  rw [nextT, eval_findUpT (p := posSame x k) (eval_sameP ![k, L])]
  simp only [eval_sub, eval_add, eval_ecT, eval_var, Matrix.cons_val_zero, eval_const]

section Step

variable {n s t : ℕ} {E : List (ℕ × ℕ)}
  (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t))
include h

theorem eval_nextT {k : ℕ} (hk : k < 2 * E.length) (L : ℕ) :
    eval nextT x ![k, L] = encode (nextDart n E k) := by
  have hc := edgeCount_eq_of_bitDecode h
  rw [eval_nextT_raw, show posSame x k = sameClass n E k from funext (posSame_eq h hk), hc,
    ← two_mul]
  rfl

theorem eval_prevT {k : ℕ} (hk : k < 2 * E.length) (L : ℕ) :
    eval prevT x ![k, L] = encode (prevDart n E k) := by
  rw [prevT, eval_findDownT (p := posSame x k) (eval_sameP ![k, L]),
    show posSame x k = sameClass n E k from funext (posSame_eq h hk)]
  rfl

end Step

theorem eval_resolveT (r : Tm 2) (k L : ℕ) (o : Option ℕ) (hr : eval r x ![k, L] = encode o) :
    eval (resolveT r) x ![k, L] = o.getD k := by
  rw [resolveT, eval_letT, eval_ite, eval_accV, hr]
  cases o with
  | none => rfl
  | some j => simp

theorem eval_partnerT (k L : ℕ) : eval partnerT x ![k, L] = dartPartner k := by
  rw [partnerT, eval_ite, eval_parityT, dartPartner]
  change (if k % 2 = 0 then eval (add (var 0) (const 1) : Tm 2) x ![k, L]
    else eval (sub (var 0) (const 1) : Tm 2) x ![k, L]) = _
  rfl

section StepEval

variable {d : ℕ} (hd : 2 ≤ d)

theorem finProdFinEquiv_lab0_lab0 : (finProdFinEquiv (lab0 hd, lab0 hd)).val = 0 := by
  simp [lab0]

theorem finProdFinEquiv_lab0_lab1 : (finProdFinEquiv (lab0 hd, lab1 hd)).val = 1 := by
  simp [lab0, lab1]

theorem finProdFinEquiv_lab1_lab0 : (finProdFinEquiv (lab1 hd, lab0 hd)).val = d := by
  simp [lab0, lab1]

theorem finProdFinEquiv_eq_iff_of {l p : Fin d × Fin d} {c : ℕ}
    (hp : (finProdFinEquiv p).val = c) : (finProdFinEquiv l).val = c ↔ l = p := by
  rw [← hp, Fin.val_inj, finProdFinEquiv.apply_eq_iff_eq]

theorem finProdFinEquiv_eq_zero_iff (l : Fin d × Fin d) :
    (finProdFinEquiv l).val = 0 ↔ l = (lab0 hd, lab0 hd) :=
  finProdFinEquiv_eq_iff_of (finProdFinEquiv_lab0_lab0 hd)

theorem finProdFinEquiv_eq_one_iff (l : Fin d × Fin d) :
    (finProdFinEquiv l).val = 1 ↔ l = (lab0 hd, lab1 hd) :=
  finProdFinEquiv_eq_iff_of (finProdFinEquiv_lab0_lab1 hd)

theorem finProdFinEquiv_eq_d_iff (l : Fin d × Fin d) :
    (finProdFinEquiv l).val = d ↔ l = (lab1 hd, lab0 hd) :=
  finProdFinEquiv_eq_iff_of (finProdFinEquiv_lab1_lab0 hd)

variable {n s t : ℕ} {E : List (ℕ × ℕ)}
  (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t))
include h

theorem eval_dartStepT_zero' {k : ℕ} (hk : k < 2 * E.length) (l : Fin d × Fin d) :
    eval (dartStepT d 0) x ![k, (finProdFinEquiv l).val] =
      (dartStep n E (lab0 hd) (lab1 hd) k l).1 := by
  have hv : eval (validAt (var 0) : Tm 2) x ![k, (finProdFinEquiv l).val] =
      (dartValid n E k).toNat := by
    rw [eval_validAt, posValid_eq h]; rfl
  have hn := eval_resolveT (x := x) nextT k _ _ (eval_nextT h hk (finProdFinEquiv l).val)
  have hp := eval_resolveT (x := x) prevT k _ _ (eval_prevT h hk (finProdFinEquiv l).val)
  have hab := lab0_ne_lab1 hd
  change eval (stepDartT d) x ![k, (finProdFinEquiv l).val] = _
  simp only [stepDartT, eval_ite, hv, eval_eqAt, eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_const, hn, hp, eval_partnerT, finProdFinEquiv_eq_zero_iff hd,
    finProdFinEquiv_eq_one_iff hd, finProdFinEquiv_eq_d_iff hd]
  unfold dartStep
  by_cases hvk : dartValid n E k = true
  · by_cases ha : l = (lab0 hd, lab0 hd)
    · simp [hvk, ha]
    · by_cases hb : l = (lab0 hd, lab1 hd)
      · rcases hnd : nextDart n E k with _ | j <;> simp [hvk, hb, hab.symm]
      · by_cases hc : l = (lab1 hd, lab0 hd)
        · rcases hpd : prevDart n E k with _ | j <;> simp [hvk, hc, hab, hab.symm]
        · simp [hvk, ha, hb, hc]
  · simp [hvk]

theorem eval_dartStepT_one' {k : ℕ} (hk : k < 2 * E.length) (l : Fin d × Fin d) :
    eval (dartStepT d 1) x ![k, (finProdFinEquiv l).val] =
      (finProdFinEquiv (dartStep n E (lab0 hd) (lab1 hd) k l).2).val := by
  have hv : eval (validAt (var 0) : Tm 2) x ![k, (finProdFinEquiv l).val] =
      (dartValid n E k).toNat := by
    rw [eval_validAt, posValid_eq h]; rfl
  have hn := eval_nextT h hk (finProdFinEquiv l).val
  have hp := eval_prevT h hk (finProdFinEquiv l).val
  have hab := lab0_ne_lab1 hd
  change eval (stepLabelT d) x ![k, (finProdFinEquiv l).val] = _
  simp only [stepLabelT, eval_ite, hv, eval_eqAt, eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_const, hn, hp, finProdFinEquiv_eq_zero_iff hd,
    finProdFinEquiv_eq_one_iff hd, finProdFinEquiv_eq_d_iff hd]
  unfold dartStep
  by_cases hvk : dartValid n E k = true
  · by_cases ha : l = (lab0 hd, lab0 hd)
    · simp [hvk, ha]
    · by_cases hb : l = (lab0 hd, lab1 hd)
      · rcases hnd : nextDart n E k with _ | j <;>
          simp [hvk, hb, hab.symm, finProdFinEquiv_lab0_lab1 hd, finProdFinEquiv_lab1_lab0 hd]
      · by_cases hc : l = (lab1 hd, lab0 hd)
        · rcases hpd : prevDart n E k with _ | j <;>
            simp [hvk, hc, hab, hab.symm, finProdFinEquiv_lab0_lab1 hd,
              finProdFinEquiv_lab1_lab0 hd]
        · simp [hvk, ha, hb, hc]
  · simp [hvk]

end StepEval

/-- **The dart term of a step.** If `x` decodes to `i` and `k < 2 |E|`, the value of
`dartStepT d 0` at the dart `k` and the label number of `l` is the dart of
`dartStep i.1 i.2.1 (lab0 hd) (lab1 hd) k l`. -/
theorem eval_dartStepT_zero {d : ℕ} (hd : 2 ≤ d) {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) {k : ℕ}
    (hk : k < 2 * i.2.1.length) (l : Fin d × Fin d) :
    eval (dartStepT d 0) x ![k, (finProdFinEquiv l).val] =
      (dartStep i.1 i.2.1 (lab0 hd) (lab1 hd) k l).1 := by
  obtain ⟨n, E, s, t⟩ := i
  exact eval_dartStepT_zero' hd h hk l

/-- **The label term of a step.** If `x` decodes to `i` and `k < 2 |E|`, the value of
`dartStepT d 1` at the dart `k` and the label number of `l` is the label number of the label of
`dartStep i.1 i.2.1 (lab0 hd) (lab1 hd) k l`. -/
theorem eval_dartStepT_one {d : ℕ} (hd : 2 ≤ d) {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) {k : ℕ}
    (hk : k < 2 * i.2.1.length) (l : Fin d × Fin d) :
    eval (dartStepT d 1) x ![k, (finProdFinEquiv l).val] =
      (finProdFinEquiv (dartStep i.1 i.2.1 (lab0 hd) (lab1 hd) k l).2).val := by
  obtain ⟨n, E, s, t⟩ := i
  exact eval_dartStepT_one' hd h hk l

/-! ### Bounds of a step -/

section StepBounds

variable {d k L : ℕ} (hB : 32 * (x.length + 1) ≤ B) (hdd : d * d ≤ B) (hd : 2 ≤ d)
  (hk : k < 2 * edgeCount x) (hL : L < d * d)
include hB hdd hd hk hL

omit hdd hd hL in
theorem bounded_sameP {acc : Fin 2 → ℕ} (hacc : acc 0 < B) :
    Bounded B x sameP (Fin.append ![k, L] acc) := by
  have hec := edgeCount_le x
  have hk0 : Bounded B x (var (Fin.castAdd 2 0) : Tm (2 + 2)) (Fin.append ![k, L] acc) := by
    rw [bounded_var, Fin.append_left]; change k < B; omega
  exact bounded_valueAt hB (by rw [bounded_accV]; exact hacc) (bounded_dartSpanT hB hk0)
    (by rw [evalSpan_dartSpanT]; exact fits_endpointSpan x _ _)
    (by rw [evalSpan_dartSpanT]
        have := stride_dartSpan_le (x := x)
          (eval (var (Fin.castAdd 2 0) : Tm (2 + 2)) x (Fin.append ![k, L] acc))
        omega)

omit hdd hd hL in
theorem bounded_nextT : Bounded B x nextT ![k, L] := by
  have hec := edgeCount_le x
  refine bounded_findUpT (p := posSame x k) (eval_sameP ![k, L]) ?_ ?_ ?_ ?_
  · rw [bounded_add, bounded_var, bounded_const]
    exact ⟨by change k < B; omega, by omega, by change k + 1 < B; omega⟩
  · rw [bounded_sub, bounded_add, eval_ecT, bounded_add, bounded_var, bounded_const]
    exact ⟨⟨bounded_ecT hB, bounded_ecT hB, by omega⟩, by change k < B; omega, by omega,
      by change k + 1 < B; omega⟩
  · simp only [eval_sub, eval_add, eval_ecT, eval_var, Matrix.cons_val_zero, eval_const]; omega
  · intro acc hacc
    simp only [eval_sub, eval_add, eval_ecT, eval_var, Matrix.cons_val_zero, eval_const] at hacc
    exact bounded_sameP hB hk (by omega)

omit hdd hd hL in
theorem bounded_prevT : Bounded B x prevT ![k, L] := by
  have hec := edgeCount_le x
  refine bounded_findDownT (p := posSame x k) (eval_sameP ![k, L]) ?_ ?_ ?_
  · rw [bounded_var]; change k < B; omega
  · change k + 1 < B; omega
  · intro acc hacc
    exact bounded_sameP hB hk (by change acc 0 < k at hacc; omega)

omit hdd hd hL in
theorem bounded_resolveT {r : Tm 2} (hr : Bounded B x r ![k, L])
    (hle : eval r x ![k, L] ≤ 2 * edgeCount x) : Bounded B x (resolveT r) ![k, L] := by
  have hec := edgeCount_le x
  refine bounded_letT hr (bounded_ite_of (by simp only [bounded_accV]; omega) (fun _ => ?_)
    (fun _ => ?_))
  · simp only [bounded_sub, bounded_accV, bounded_const]; exact ⟨by omega, by omega⟩
  · rw [bounded_var, Fin.append_left]; change k < B; omega

/-- **Bounds of a step.** For `32 (|x| + 1) ≤ B`, `d² ≤ B`, `2 ≤ d`, a dart `k < 2 · edgeCount x`
and a label number `L < d²`, both terms of `dartStepT d` are bounded by `B`. -/
theorem bounded_dartStepT (j : Fin 2) : Bounded B x (dartStepT d j) ![k, L] := by
  have hec := edgeCount_le x
  have hdlt : d < d * d := by nlinarith
  have hk' : Bounded B x (var 0 : Tm 2) ![k, L] := by rw [bounded_var]; change k < B; omega
  have hL' : Bounded B x (var 1 : Tm 2) ![k, L] := by rw [bounded_var]; change L < B; omega
  have hcd : ∀ c : ℕ, c ≤ d → Bounded B x (const c : Tm 2) ![k, L] := fun c hc => by
    rw [bounded_const]; omega
  have heq : ∀ c : ℕ, c ≤ d → Bounded B x (eqAt (var 1) (const c) : Tm 2) ![k, L] := fun c hc =>
    bounded_eqAt hL' (hcd c hc) (by omega)
  have hnle : eval nextT x ![k, L] ≤ 2 * edgeCount x := by
    rw [eval_nextT_raw]
    have := encode_findUp_le (posSame x k) (k + 1) (edgeCount x + edgeCount x - (k + 1))
    omega
  have hple : eval prevT x ![k, L] ≤ 2 * edgeCount x := by
    rw [prevT, eval_findDownT (p := posSame x k) (eval_sameP ![k, L])]
    have := encode_findDown_le (posSame x k) (eval (var 0 : Tm 2) x ![k, L])
    change _ ≤ k at this
    omega
  have hval := bounded_validAt hB hk'
  have hnext := bounded_nextT (L := L) hB hk
  have hprev := bounded_prevT (L := L) hB hk
  fin_cases j
  · change Bounded B x (stepDartT d) ![k, L]
    refine bounded_ite_of hval (fun _ => ?_) (fun _ => hk')
    refine bounded_ite_of (heq 0 (by omega)) (fun _ => ?_) (fun _ => ?_)
    · refine bounded_ite_of (bounded_parityT hk') (fun _ => ?_) (fun _ => ?_)
      · rw [bounded_sub, bounded_const]; exact ⟨hk', by omega⟩
      · rw [bounded_add, bounded_const, eval_const]
        exact ⟨hk', by omega, by change k + 1 < B; omega⟩
    · refine bounded_ite_of (heq 1 (by omega))
        (fun _ => bounded_resolveT hB hk hnext hnle) (fun _ => ?_)
      exact bounded_ite_of (heq d le_rfl) (fun _ => bounded_resolveT hB hk hprev hple)
        (fun _ => hk')
  · change Bounded B x (stepLabelT d) ![k, L]
    refine bounded_ite_of hval (fun _ => ?_) (fun _ => hL')
    refine bounded_ite_of (heq 0 (by omega)) (fun _ => hL') (fun _ => ?_)
    refine bounded_ite_of (heq 1 (by omega)) (fun _ => ?_) (fun _ => ?_)
    · exact bounded_ite_of hnext (fun _ => hcd d le_rfl) (fun _ => hL')
    · exact bounded_ite_of (heq d le_rfl)
        (fun _ => bounded_ite_of hprev (fun _ => hcd 1 (by omega)) (fun _ => hL')) (fun _ => hL')

end StepBounds

end Cslib.Complexity.USTCON.Program
