/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ScanIterate
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Internal polynomial-time unary-to-binary converter and generic 5-bit rotating symbol-queue emitter
infrastructure for the 3-DIMENSIONAL MATCHING hardness reduction.

Uses the shared potential-bounded scan-iteration lemmas `scan_length_le` and `isPolyTime_iter`
from `CSLibExt.Computability.Complexity.PolynomialEncoding.ScanIterate`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal

open Cslib.Complexity MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.StreamScan

/- ### Quadratic padding and padded scan iteration -/

/- Quadratic unary padding: prepends `|x|²` ones and one zero to `x`. -/
private def padSq (x : List Bool) : List Bool :=
  List.replicate (x.length * x.length) true ++ false :: x

section PadSqMachine

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity.PolynomialEncoding

private def padSqProg : Fin 9 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 9) Bool
  | 0 => moveB 0 2 some id 0 1
  | 1 => splitB 2 0 3 some id id 1 2
  | 2 => .push 3 (fun _ => false) (.goto fun _ => 3)
  | 3 => moveB 0 2 some id 3 4
  | 4 => splitB 2 0 1 some id id 4 5
  | 5 => .pop 1 (fun _ o => o.isSome) <| .branch id (.goto fun _ => 6) (.goto fun _ => 8)
  | 6 => moveB 0 2 some id 6 7
  | 7 => splitB 2 0 3 some id (fun _ => true) 7 5
  | 8 => .halt

private def padSqSt (x c t o : List Bool) : Fin 4 → List Bool
  | 0 => x
  | 1 => c
  | 2 => t
  | 3 => o

private theorem padSq_loop (x : List Bool) : ∀ (c o : List Bool) (v : Bool),
    Run padSqProg (c.length * (2 * x.length + 3) + 1)
      ⟨some 5, v, padSqSt x c [] o⟩
      ⟨some 8, false, padSqSt x [] [] (List.replicate (c.length * x.length) true ++ o)⟩
  | [], o, v => by
    have h : Run padSqProg 1 ⟨some 5, v, padSqSt x [] [] o⟩ ⟨some 8, false, padSqSt x [] [] o⟩ := by
      apply Run.single
      simp only [padSqProg, TM2.stepAux, padSqSt, List.head?_nil, Option.isSome_none, id_eq,
        Bool.cond_false, List.tail_nil, TM2.Cfg.mk.injEq, true_and]
      funext k
      fin_cases k <;> rfl
    simpa using h
  | b :: c, o, v => by
    have hpop : Run padSqProg 1 ⟨some 5, v, padSqSt x (b :: c) [] o⟩
        ⟨some 6, true, padSqSt x c [] o⟩ := by
      apply Run.single
      simp only [padSqProg, TM2.stepAux, padSqSt, List.head?_cons, Option.isSome_some, id_eq,
        Bool.cond_true, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
      funext k
      fin_cases k <;> rfl
    obtain ⟨S₁, r₁, hx, ht, ho, hf⟩ := copyB_run (M := padSqProg) (a := (0 : Fin 4)) (b := 3)
      (t := 2) (da := some) (dt := some) (ga := id) (gb := fun _ => true) (gt := id)
      (first := 6) (second := 7) (next := 5) rfl rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) x [] true (padSqSt x c [] o) (by simp [padSqSt]) rfl rfl
    have hS₁ : S₁ = padSqSt x c [] (List.replicate x.length true ++ o) := by
      funext k
      fin_cases k
      · exact hx
      · exact hf 1 (by decide) (by decide) (by decide)
      · exact ht
      · simpa [padSqSt, List.map_const'] using ho
    rw [hS₁] at r₁
    have hrest := padSq_loop x c (List.replicate x.length true ++ o) false
    have hrep : List.replicate (c.length * x.length) true ++ (List.replicate x.length true ++ o) =
        List.replicate ((b :: c).length * x.length) true ++ o := by
      rw [← List.append_assoc, ← List.replicate_add]
      congr 2
      simp [Nat.add_mul, Nat.add_comm]
    rw [hrep] at hrest
    exact ((hpop.trans r₁).trans hrest).of_eq (by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

private theorem isPolyTime_padSq : IsPolyTime padSq := by
  let comp : Host.Comp := {
    K := Fin 4, Γ := fun _ => Bool, L := Fin 9, prog := padSqProg,
    ks := [0, 1, 2, 3], ks_nodup := by decide, mem_ks := by decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 3) (gX := id)
    (start := 0) (done := 8) (Equiv.refl Bool) padSq
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 6) rfl
  intro x
  have hinit : update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id) = padSqSt x [] [] [] := by
    funext k; fin_cases k <;> simp [padSqSt]
  obtain ⟨S₁, r₁, h10, h12, h13, h1f⟩ := copyB_run (M := padSqProg) (a := (0 : Fin 4)) (b := 3)
    (t := 2) (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := 0) (second := 1) (next := 2) rfl rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) x [] false (padSqSt x [] [] []) (by simp [padSqSt]) rfl rfl
  have hS₁ : S₁ = padSqSt x [] [] x := by
    funext k; fin_cases k
    · exact h10
    · exact h1f 1 (by decide) (by decide) (by decide)
    · exact h12
    · simpa [padSqSt] using h13
  rw [hS₁] at r₁
  have r₂ : Run padSqProg 1 ⟨some 2, false, padSqSt x [] [] x⟩
      ⟨some 3, false, padSqSt x [] [] (false :: x)⟩ := by
    apply Run.single
    simp only [padSqProg, TM2.stepAux, padSqSt, TM2.Cfg.mk.injEq, true_and]
    funext k; fin_cases k <;> rfl
  obtain ⟨S₃, r₃, h30, h32, h31, h3f⟩ := copyB_run (M := padSqProg) (a := (0 : Fin 4)) (b := 1)
    (t := 2) (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := 3) (second := 4) (next := 5) rfl rfl (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) x [] false (padSqSt x [] [] (false :: x))
    (by simp [padSqSt]) rfl rfl
  have hS₃ : S₃ = padSqSt x x [] (false :: x) := by
    funext k; fin_cases k
    · exact h30
    · simpa [padSqSt] using h31
    · exact h32
    · exact h3f 3 (by decide) (by decide) (by decide)
  rw [hS₃] at r₃
  have r₄ := padSq_loop x x (false :: x) false
  refine ⟨false, padSqSt x [] [] (padSq x), ?_, by simp [padSqSt, comp]⟩
  change RunLe padSqProg _ ⟨some 0, false, update _ 0 (x.map id)⟩ _
  rw [hinit]
  apply (((r₁.trans r₂).trans r₃).trans r₄).le
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, sq]
  nlinarith

end PadSqMachine

/- Prepend a constant prefix `w` to a bit string via a two-state finite-state scan. -/
def prependConst (w : List Bool) : List Bool → List Bool :=
  scan (fun q b => (true, if q then [b] else w ++ [b])) (fun q => if q then [] else w) false

theorem prependConst_eq (w x : List Bool) : prependConst w x = w ++ x := by
  have tail : ∀ y, scan (fun q b => (true, if q then [b] else w ++ [b]))
      (fun q => if q then [] else w) true y = y := fun y => by
    induction y with
    | nil => rfl
    | cons b y ih => simp [scan, ih]
  cases x with
  | nil => simp [prependConst, scan]
  | cons b x => simp [prependConst, scan, tail]

theorem isPolyTime_prependConst (w : List Bool) : IsPolyTime (prependConst w) :=
  polyScan _ _ _

/- Iterated quadratic padding: `padN d x` has `d + 1` leading `1* 0` pad blocks followed by `x`,
with total length at least `(x.length + 7) ^ (2 ^ d)`. -/
def padN : ℕ → List Bool → List Bool
  | 0, x => prependConst (List.replicate 6 true ++ [false]) x
  | d + 1, x => padSq (padN d x)

theorem isPolyTime_padN : ∀ d, IsPolyTime (padN d)
  | 0 => isPolyTime_prependConst _
  | d + 1 => (isPolyTime_padN d).comp isPolyTime_padSq

theorem padN_length_ge : ∀ d (x : List Bool), (x.length + 7) ^ (2 ^ d) ≤ (padN d x).length
  | 0, x => by simp [padN, prependConst_eq]
  | d + 1, x => by
    have ih := padN_length_ge d x
    have hpow : (x.length + 7) ^ (2 ^ (d + 1)) = ((x.length + 7) ^ (2 ^ d)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [hpow, sq]
    simp only [padN, padSq, List.length_append, List.length_replicate, List.length_cons]
    have hmul := Nat.mul_le_mul ih ih
    omega

/- Drop `k` leading `1* 0` blocks from a bit string. -/
private def stripPadsStep (k : ℕ) (q : Fin (k + 1)) (b : Bool) : Fin (k + 1) × List Bool :=
  if h : q.val < k then
    if b then (q, []) else (⟨q.val + 1, by omega⟩, [])
  else (q, [b])

private def stripPads (k : ℕ) : List Bool → List Bool :=
  scan (stripPadsStep k) (fun _ => []) ⟨0, Nat.zero_lt_succ k⟩

private theorem isPolyTime_stripPads (k : ℕ) : IsPolyTime (stripPads k) :=
  polyScan _ _ _

private theorem stripPads_tail (k : ℕ) (x : List Bool) :
    scan (stripPadsStep k) (fun _ => []) ⟨k, Nat.lt_succ_self k⟩ x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, stripPadsStep, ih]

private theorem stripPads_block (k : ℕ) (j : ℕ) (hj : j < k) (p : ℕ) (r : List Bool) :
    scan (stripPadsStep k) (fun _ => []) ⟨j, by omega⟩ (List.replicate p true ++ false :: r) =
      scan (stripPadsStep k) (fun _ => []) ⟨j + 1, by omega⟩ r := by
  induction p with
  | zero => simp [scan, stripPadsStep, hj]
  | succ p ih => simp [List.replicate_succ, scan, stripPadsStep, hj, ih]

/- Copy `k` leading `1* 0` pad blocks unchanged, then run `scan st fi q0` on the remainder. -/
private def padScanStep (k : ℕ) {Q : Type} (st : Q → Bool → Q × List Bool) (q0 : Q) :
    Fin k ⊕ Q → Bool → (Fin k ⊕ Q) × List Bool
  | .inl j, b =>
    if b then (.inl j, [true])
    else if h : j.val + 1 < k then (.inl ⟨j.val + 1, h⟩, [false])
    else (.inr q0, [false])
  | .inr q, b =>
    let r := st q b
    (.inr r.1, r.2)

private def padScanFin (k : ℕ) {Q : Type} (fi : Q → List Bool) : Fin k ⊕ Q → List Bool
  | .inl _ => []
  | .inr q => fi q

private def padScan (k : ℕ) {Q : Type} (st : Q → Bool → Q × List Bool) (fi : Q → List Bool)
    (q0 : Q) (hk : 0 < k) : List Bool → List Bool :=
  scan (padScanStep k st q0) (padScanFin k fi) (.inl ⟨0, hk⟩)

private theorem padScan_inr (k : ℕ) {Q : Type} (st : Q → Bool → Q × List Bool)
    (fi : Q → List Bool) (q0 : Q) (q : Q) (x : List Bool) :
    scan (padScanStep k st q0) (padScanFin k fi) (.inr q) x = scan st fi q x := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => simp [scan, padScanStep, ih]

private theorem padScan_block (k : ℕ) {Q : Type} (st : Q → Bool → Q × List Bool)
    (fi : Q → List Bool) (q0 : Q) (j : ℕ) (hj : j < k) (p : ℕ) (r : List Bool) :
    scan (padScanStep k st q0) (padScanFin k fi) (.inl ⟨j, hj⟩)
        (List.replicate p true ++ false :: r) =
      List.replicate p true ++ false ::
        scan (padScanStep k st q0) (padScanFin k fi)
          (if h : j + 1 < k then .inl ⟨j + 1, h⟩ else .inr q0) r := by
  induction p with
  | zero =>
    by_cases h : j + 1 < k
    · simp [scan, padScanStep, h]
    · simp [scan, padScanStep, h]
  | succ p ih =>
    simp [List.replicate_succ, scan, padScanStep, ih]

private theorem padScan_padN (d : ℕ) {Q : Type} (st : Q → Bool → Q × List Bool)
    (fi : Q → List Bool) (q0 : Q) :
    ∀ x, ∃ pre, padN d x = pre ++ x ∧
      (∀ t y, (padScan (d + 1) st fi q0 (Nat.zero_lt_succ d))^[t] (pre ++ y) =
        pre ++ (scan st fi q0)^[t] y) ∧
      (∀ y, stripPads (d + 1) (pre ++ y) = y) := by
  have hpre : ∀ d x, ∃ ps : List ℕ, ps.length = d + 1 ∧
      padN d x = (ps.flatMap fun p => List.replicate p true ++ [false]) ++ x := by
    intro d
    induction d with
    | zero =>
      intro x
      exact ⟨[6], rfl, by simp [padN, prependConst_eq]⟩
    | succ d ih =>
      intro x
      obtain ⟨ps, hlen, heq⟩ := ih x
      refine ⟨((padN d x).length * (padN d x).length) :: ps, by simp [hlen], ?_⟩
      simp only [padN, padSq, List.flatMap_cons, List.append_assoc, List.singleton_append]
      rw [← List.append_assoc, heq]
      simp [List.append_assoc]
  intro x
  obtain ⟨ps, hlen, heq⟩ := hpre d x
  let pre := ps.flatMap fun p => List.replicate p true ++ [false]
  have hstep : ∀ y, padScan (d + 1) st fi q0 (Nat.zero_lt_succ d) (pre ++ y) =
      pre ++ scan st fi q0 y := by
    have walk : ∀ (ls : List ℕ) (j : ℕ) (hj : j + ls.length = d + 1) (hl : 0 < ls.length)
        (y : List Bool),
        scan (padScanStep (d + 1) st q0) (padScanFin (d + 1) fi) (.inl ⟨j, by omega⟩)
          ((ls.flatMap fun p => List.replicate p true ++ [false]) ++ y) =
        (ls.flatMap fun p => List.replicate p true ++ [false]) ++ scan st fi q0 y := by
      intro ls
      induction ls with
      | nil => intro _ _ hl _; simp at hl
      | cons p ls ih =>
        intro j hj _ y
        simp only [List.flatMap_cons, List.append_assoc, List.cons_append]
        rw [padScan_block (d + 1) st fi q0 j (by omega) p]
        cases ls with
        | nil =>
          have hnot : ¬ (j + 1 < d + 1) := by simp at hj; omega
          simp [hnot, padScan_inr]
        | cons p' ls' =>
          have hlt : j + 1 < d + 1 := by simp at hj; omega
          simp only [dite_eq_left hlt]
          have := ih (j + 1) (by simp at hj ⊢; omega) (by simp) y
          simpa [List.flatMap_cons, List.append_assoc] using this
    intro y
    exact walk ps 0 (by omega) (by omega) y
  have hstrip : ∀ y, stripPads (d + 1) (pre ++ y) = y := by
    have walk : ∀ (ls : List ℕ) (j : ℕ) (hj : j + ls.length = d + 1) (y : List Bool),
        scan (stripPadsStep (d + 1)) (fun _ => []) ⟨j, by omega⟩
          ((ls.flatMap fun p => List.replicate p true ++ [false]) ++ y) = y := by
      intro ls
      induction ls with
      | nil =>
        intro j hj y
        have hjk : (⟨j, by omega⟩ : Fin (d + 2)) = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := by
          apply Fin.ext; simp at hj ⊢; omega
        simpa [hjk] using stripPads_tail (d + 1) y
      | cons p ls ih =>
        intro j hj y
        simp only [List.flatMap_cons, List.append_assoc, List.cons_append]
        rw [stripPads_block (d + 1) j (by simp at hj; omega) p]
        exact ih (j + 1) (by simp at hj; omega) y
    intro y
    exact walk ps 0 (by omega) y
  refine ⟨pre, heq, fun t y => ?_, hstrip⟩
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, ih]

private theorem padScan_length_le (k : ℕ) (hk : 0 < k) {Q : Type}
    (st : Q → Bool → Q × List Bool) (fi : Q → List Bool) (q0 : Q) (c : ℕ)
    (hc : ∀ l, (scan st fi q0 l).length ≤ l.length + c) (l : List Bool) :
    (padScan k st fi q0 hk l).length ≤ l.length + c := by
  have aux : ∀ (l : List Bool) (j : Fin k),
      (scan (padScanStep k st q0) (padScanFin k fi) (.inl j) l).length ≤ l.length + c := by
    intro l
    induction l with
    | nil => intro j; simp [scan, padScanFin]
    | cons b l ih =>
      intro j
      cases b with
      | true =>
        have h := ih j
        simp only [scan, padScanStep, ↓reduceIte, List.singleton_append, List.length_cons] at h ⊢
        omega
      | false =>
        by_cases hj : j.val + 1 < k
        · have h := ih ⟨j.val + 1, hj⟩
          simp only [scan, padScanStep, Bool.false_eq_true, ↓reduceIte, dite_eq_left hj,
            List.singleton_append, List.length_cons] at h ⊢
          omega
        · have h := hc l
          simp only [scan, padScanStep, Bool.false_eq_true, ↓reduceIte, dite_eq_right hj,
            List.singleton_append, List.length_cons, padScan_inr] at h ⊢
          omega
  exact aux l ⟨0, hk⟩

/- Run an iterated finite-state scan on `init x` with a `padN d` iteration budget, then extract
with `ex`. -/
def runPadded (d : ℕ) {Q : Type} (st : Q → Bool → Q × List Bool) (fi : Q → List Bool)
    (q0 : Q) (init ex : List Bool → List Bool) (x : List Bool) : List Bool :=
  ex (stripPads (d + 1)
    ((padScan (d + 1) st fi q0 (Nat.zero_lt_succ d))^[3 * (padN d (init x)).length + 1]
      (padN d (init x))))

theorem isPolyTime_runPadded (d : ℕ) {Q : Type} [Finite Q]
    (st : Q → Bool → Q × List Bool) (fi : Q → List Bool) (q0 : Q)
    {init ex : List Bool → List Bool} (hi : IsPolyTime init) (he : IsPolyTime ex)
    (c : ℕ) (hc : ∀ l, (scan st fi q0 l).length ≤ l.length + c) :
    IsPolyTime (runPadded d st fi q0 init ex) := by
  let _ := Fintype.ofFinite Q
  exact isPolyTime_iter (hi.comp (isPolyTime_padN d)) ((isPolyTime_stripPads (d + 1)).comp he)
    (padScanStep (d + 1) st q0) (padScanFin (d + 1) fi) (.inl ⟨0, Nat.zero_lt_succ d⟩) c
    (padScan_length_le (d + 1) (Nat.zero_lt_succ d) st fi q0 c hc)

theorem runPadded_eq (d : ℕ) {Q : Type} (st : Q → Bool → Q × List Bool)
    (fi : Q → List Bool) (q0 : Q) (init ex : List Bool → List Bool) (x : List Bool) :
    runPadded d st fi q0 init ex x =
      ex ((scan st fi q0)^[3 * (padN d (init x)).length + 1] (init x)) := by
  obtain ⟨pre, hpad, hiter, hstrip⟩ := padScan_padN d st fi q0 (init x)
  unfold runPadded
  have h1 : (padScan (d + 1) st fi q0 (Nat.zero_lt_succ d))^[3 * (padN d (init x)).length + 1]
      (padN d (init x)) = pre ++ (scan st fi q0)^[3 * (padN d (init x)).length + 1] (init x) := by
    rw [hpad, hiter]
  rw [h1, hstrip]

/- ### Batch unary-to-binary instance conversion -/

/- Doubled unary encoding of a natural number: `2 * a` ones followed by one zero. -/
@[expose] def uNum (a : ℕ) : List Bool := List.replicate (2 * a) true ++ [false]

/- Doubled unary encoding of a triple `(x, y, z)`. -/
@[expose] def uTriple (t : ℕ × ℕ × ℕ) : List Bool := uNum t.1 ++ uNum t.2.1 ++ uNum t.2.2

/- Doubled unary encoding of a 3-DIMENSIONAL MATCHING instance. -/
@[expose] def uInst (i : ThreeDimensionalMatchingInstance) : List Bool :=
  uNum i.1 ++ i.2.flatMap uTriple

/- Paired unary-and-binary representation `(1^(2a) 0, delimit (encodeNat b))`. -/
private def ubPair (a b : ℕ) : List Bool :=
  List.replicate (2 * a) true ++ false :: delimit (Computability.encodeNat b)

private def initBin : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), if b then [true] else [false, false])) (fun _ => []) ()

private theorem isPolyTime_initBin : IsPolyTime initBin := polyScan _ _ _

private theorem initBin_append (u v : List Bool) : initBin (u ++ v) = initBin u ++ initBin v := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append]
    change (if b then [true] else [false, false]) ++ initBin (u ++ v) =
      ((if b then [true] else [false, false]) ++ initBin u) ++ initBin v
    rw [ih, List.append_assoc]

private theorem initBin_uNum (a : ℕ) : initBin (uNum a) = ubPair a 0 := by
  have hrep : ∀ k, initBin (List.replicate k true) = List.replicate k true := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change true :: initBin (List.replicate k true) = true :: List.replicate k true
      rw [ih]
  rw [uNum, initBin_append, hrep]
  rfl

private theorem initBin_uInst (i : ThreeDimensionalMatchingInstance) :
    initBin (uInst i) =
      (i.1 :: i.2.flatMap fun t => [t.1, t.2.1, t.2.2]).flatMap fun a => ubPair a 0 := by
  rw [uInst, initBin_append, initBin_uNum]
  simp only [List.flatMap_cons]
  congr 1
  induction i.2 with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, uTriple, initBin_append, initBin_uNum, ih, List.flatMap_append,
      List.flatMap_nil, List.append_nil, List.append_assoc]

/- LSB-first binary increment on `Computability.encodeNat`. -/
private def succBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: succBits bs

private theorem succBits_encodePosNum (p : PosNum) :
    succBits (Computability.encodePosNum p) = Computability.encodePosNum (PosNum.succ p) := by
  induction p with
  | one => rfl
  | bit0 p _ => rfl
  | bit1 p ih => simp [Computability.encodePosNum, succBits, PosNum.succ, ih]

private theorem succBits_encodeNat (b : ℕ) :
    succBits (Computability.encodeNat b) = Computability.encodeNat (b + 1) := by
  change succBits (Computability.encodeNum (b : Num)) =
    Computability.encodeNum ((b + 1 : ℕ) : Num)
  rw [Nat.cast_succ]
  cases h : (b : Num) with
  | zero => rfl
  | pos p =>
    have hadd : Num.pos p + 1 = Num.pos (PosNum.succ p) := by cases p <;> rfl
    rw [hadd]
    exact succBits_encodePosNum p

private inductive IncQ
  | u0 | u1 | uDrop | copyM | copyB | incM (c : Bool) | incB (c : Bool)
  deriving DecidableEq, Fintype

private def incStep : IncQ → Bool → IncQ × List Bool
  | .u0, true => (.u1, [])
  | .u0, false => (.copyM, [false])
  | .u1, true => (.uDrop, [])
  | .u1, false => (.copyM, [true, false])
  | .uDrop, true => (.uDrop, [true])
  | .uDrop, false => (.incM true, [false])
  | .copyM, true => (.copyB, [true])
  | .copyM, false => (.u0, [false])
  | .copyB, b => (.copyM, [b])
  | .incM c, true => (.incB c, [true])
  | .incM true, false => (.u0, [true, true, false])
  | .incM false, false => (.u0, [false])
  | .incB false, b => (.incM false, [b])
  | .incB true, true => (.incM true, [false])
  | .incB true, false => (.incM false, [true])

private def incAll : List Bool → List Bool := scan incStep (fun _ => []) .u0

private def incPot : IncQ → ℕ
  | .u0 | .copyM | .copyB | .incM false | .incB false => 0
  | .u1 => 1
  | .uDrop | .incM true | .incB true => 2

private theorem incAll_length_le (l : List Bool) : (incAll l).length ≤ l.length := by
  simpa [incAll, incPot] using scan_length_le incStep (fun _ => []) incPot
    (fun q b => by
      cases q with
      | incM c | incB c => cases c <;> cases b <;> decide
      | _ => cases b <;> decide)
    (fun _ => Nat.zero_le _) .u0 l

private theorem incAll_copyM (bs rest : List Bool) :
    scan incStep (fun _ => []) .copyM (delimit bs ++ rest) = delimit bs ++ incAll rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, scan, incStep, ih]

private theorem incAll_incM_false (bs rest : List Bool) :
    scan incStep (fun _ => []) (.incM false) (delimit bs ++ rest) =
      delimit bs ++ incAll rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, scan, incStep, ih]

private theorem incAll_incM_true (bs rest : List Bool) :
    scan incStep (fun _ => []) (.incM true) (delimit bs ++ rest) =
      delimit (succBits bs) ++ incAll rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [delimit, scan, incStep, succBits, incAll_incM_false]
    · simp [delimit, scan, incStep, succBits, ih]

private theorem incAll_uDrop (k : ℕ) (bs rest : List Bool) :
    scan incStep (fun _ => []) .uDrop (List.replicate k true ++ false :: (delimit bs ++ rest)) =
      List.replicate k true ++ false :: (delimit (succBits bs) ++ incAll rest) := by
  induction k with
  | zero => simp [scan, incStep, incAll_incM_true]
  | succ k ih => simp [List.replicate_succ, scan, incStep, ih]

private theorem incAll_ubPair_zero (b : ℕ) (rest : List Bool) :
    incAll (ubPair 0 b ++ rest) = ubPair 0 b ++ incAll rest := by
  simp [incAll, ubPair, scan, incStep, incAll_copyM]

private theorem incAll_ubPair_succ (a b : ℕ) (rest : List Bool) :
    incAll (ubPair (a + 1) b ++ rest) = ubPair a (b + 1) ++ incAll rest := by
  have hrep : List.replicate (2 * (a + 1)) true = true :: true :: List.replicate (2 * a) true := by
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
  simp only [incAll, ubPair, hrep, List.cons_append, List.append_assoc, scan, incStep,
    List.nil_append]
  rw [incAll_uDrop, succBits_encodeNat]
  rfl

private theorem incAll_flatMap (ps : List (ℕ × ℕ)) :
    incAll (ps.flatMap fun p => ubPair p.1 p.2) =
      ps.flatMap fun p => if p.1 = 0 then ubPair 0 p.2 else ubPair (p.1 - 1) (p.2 + 1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    cases a with
    | zero => simp [List.flatMap_cons, incAll_ubPair_zero, ih]
    | succ a => simp [List.flatMap_cons, incAll_ubPair_succ, ih]

private theorem incAll_iter_flatMap (t : ℕ) (ps : List (ℕ × ℕ)) :
    incAll^[t] (ps.flatMap fun p => ubPair p.1 p.2) =
      ps.flatMap fun p => ubPair (p.1 - t) (p.2 + min p.1 t) := by
  induction t generalizing ps with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, incAll_flatMap]
    have hstep : (ps.flatMap fun p =>
          if p.1 = 0 then ubPair 0 p.2 else ubPair (p.1 - 1) (p.2 + 1)) =
        (ps.map fun p => if p.1 = 0 then (0, p.2) else (p.1 - 1, p.2 + 1)).flatMap
          fun p => ubPair p.1 p.2 := by
      rw [List.flatMap_map]
      refine List.flatMap_congr fun p _ => ?_
      split_ifs <;> rfl
    rw [hstep, ih, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    obtain ⟨a, b⟩ := p
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      congr 1 <;> omega

/- Frame the binary numbers `N, x₁, y₁, z₁, ...` into `bitEncode (N, ts)`. -/
private inductive WrapQ
  | nStart | nM | nB | tStart (k : Fin 3) | tM (k : Fin 3) | tB (k : Fin 3)
  deriving DecidableEq, Fintype

private def wrapStep : WrapQ → Bool → WrapQ × List Bool
  | .nStart, _ => (.nM, [])
  | .nM, true => (.nB, [true])
  | .nM, false => (.tStart 0, [false])
  | .nB, b => (.nM, [b])
  | .tStart k, _ => (.tM k, [])
  | .tM 0, true => (.tB 0, [])
  | .tM 0, false => (.tStart 1, [true, false])
  | .tM 1, true => (.tB 1, [])
  | .tM 1, false => (.tStart 2, [true, false])
  | .tM 2, true => (.tB 2, [])
  | .tM 2, false => (.tStart 0, [false])
  | .tB 0, b => (.tM 0, [true, true, true, b])
  | .tB 1, b => (.tM 1, [true, true, true, b])
  | .tB 2, b => (.tM 2, [true, b])

private def wrapInst : List Bool → List Bool := scan wrapStep (fun _ => []) .nStart

private theorem isPolyTime_wrapInst : IsPolyTime wrapInst := polyScan _ _ _

private theorem wrap_nM (bs rest : List Bool) :
    scan wrapStep (fun _ => []) .nM (delimit bs ++ rest) =
      delimit bs ++ scan wrapStep (fun _ => []) (.tStart 0) rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, scan, wrapStep, ih]

private theorem wrap_tM0 (bs rest : List Bool) :
    scan wrapStep (fun _ => []) (.tM 0) (delimit bs ++ rest) =
      (delimit bs).flatMap (fun b => [true, b]) ++
        scan wrapStep (fun _ => []) (.tStart 1) rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, scan, wrapStep, ih]

private theorem wrap_tM1 (bs rest : List Bool) :
    scan wrapStep (fun _ => []) (.tM 1) (delimit bs ++ rest) =
      (delimit bs).flatMap (fun b => [true, b]) ++
        scan wrapStep (fun _ => []) (.tStart 2) rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, scan, wrapStep, ih]

private theorem wrap_tM2 (bs rest : List Bool) :
    scan wrapStep (fun _ => []) (.tM 2) (delimit bs ++ rest) =
      delimit bs ++ scan wrapStep (fun _ => []) (.tStart 0) rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, scan, wrapStep, ih]

private theorem wrap_triples (ts : List (ℕ × ℕ × ℕ)) :
    scan wrapStep (fun _ => []) (.tStart 0)
        (ts.flatMap fun t => ubPair 0 t.1 ++ (ubPair 0 t.2.1 ++ ubPair 0 t.2.2)) =
      bitEncode ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨x, y, z⟩ := t
    rw [List.flatMap_cons]
    have h0 : ubPair 0 x = false :: delimit (Computability.encodeNat x) := rfl
    have h1 : ubPair 0 y = false :: delimit (Computability.encodeNat y) := rfl
    have h2 : ubPair 0 z = false :: delimit (Computability.encodeNat z) := rfl
    rw [h0, h1, h2]
    simp only [List.cons_append, List.append_assoc, scan, wrapStep, List.nil_append]
    rw [wrap_tM0]
    simp only [scan, wrapStep, List.nil_append]
    rw [wrap_tM1]
    simp only [scan, wrapStep, List.nil_append]
    rw [wrap_tM2, ih]
    change (delimit (Computability.encodeNat x)).flatMap (fun b => [true, b]) ++
        ((delimit (Computability.encodeNat y)).flatMap (fun b => [true, b]) ++
          (delimit (Computability.encodeNat z) ++ bitEncode ts)) =
      delimit (delimit (Computability.encodeNat x) ++
        (delimit (Computability.encodeNat y) ++ Computability.encodeNat z)) ++ bitEncode ts
    rw [PolynomialEncoding.FrameMap.delimit_append, PolynomialEncoding.FrameMap.delimit_append]
    simp [List.append_assoc]

/- Convert a doubled-unary 3-DIMENSIONAL MATCHING instance into its canonical `bitEncode`. -/
def unaryInstToBin (x : List Bool) : List Bool :=
  wrapInst (incAll^[3 * (initBin x).length + 1] (initBin x))

theorem isPolyTime_unaryInstToBin : IsPolyTime unaryInstToBin :=
  isPolyTime_iter isPolyTime_initBin isPolyTime_wrapInst incStep (fun _ => []) .u0 0
    (fun l => by simpa [incAll] using incAll_length_le l)

theorem unaryInstToBin_uInst (i : ThreeDimensionalMatchingInstance) :
    unaryInstToBin (uInst i) = bitEncode i := by
  let as : List ℕ := i.1 :: i.2.flatMap fun t => [t.1, t.2.1, t.2.2]
  have hinit : initBin (uInst i) = (as.map (·, 0)).flatMap fun p => ubPair p.1 p.2 := by
    rw [initBin_uInst, List.flatMap_map]
  unfold unaryInstToBin
  rw [hinit, incAll_iter_flatMap, List.flatMap_map]
  have hle : ∀ a ∈ as, a ≤ 3 * ((as.map (·, 0)).flatMap fun p => ubPair p.1 p.2).length + 1 := by
    have hmem_len : ∀ (xs : List ℕ) (a : ℕ), a ∈ xs →
        (ubPair a 0).length ≤ (xs.flatMap fun x => ubPair x 0).length := by
      intro xs
      induction xs with
      | nil => intro _ h; cases h
      | cons y xs ih =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp only [List.flatMap_cons, List.length_append]; omega
        · have := ih a ha; simp only [List.flatMap_cons, List.length_append]; omega
    intro a ha
    have hsub := hmem_len as a ha
    have heq : (as.map (·, 0)).flatMap (fun p => ubPair p.1 p.2) =
        as.flatMap (fun x => ubPair x 0) := by
      rw [List.flatMap_map]
    rw [heq]
    have hlen : (ubPair a 0).length = 2 * a + 1 + (delimit (Computability.encodeNat 0)).length := by
      simp [ubPair]
    omega
  have hdone : (as.flatMap fun a =>
        ubPair (a - (3 * ((as.map (·, 0)).flatMap fun p => ubPair p.1 p.2).length + 1))
          (0 + min a (3 * ((as.map (·, 0)).flatMap fun p => ubPair p.1 p.2).length + 1))) =
      as.flatMap fun a => ubPair 0 a := by
    refine List.flatMap_congr fun a ha => ?_
    have h := hle a ha
    rw [Nat.sub_eq_zero_of_le h, Nat.min_eq_left h, Nat.zero_add]
  change wrapInst (as.flatMap _) = bitEncode i
  rw [hdone]
  simp only [as, List.flatMap_cons]
  have hts : ∀ (ts : List (ℕ × ℕ × ℕ)),
      (ts.flatMap fun t => [t.1, t.2.1, t.2.2]).flatMap (fun a => ubPair 0 a) =
        ts.flatMap fun t => ubPair 0 t.1 ++ (ubPair 0 t.2.1 ++ ubPair 0 t.2.2) := fun ts => by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [List.flatMap_cons, ih, List.append_assoc]
  rw [hts]
  have h0 : ubPair 0 i.1 = false :: delimit (Computability.encodeNat i.1) := rfl
  rw [h0]
  simp only [wrapInst, List.cons_append, scan, wrapStep, List.nil_append]
  rw [wrap_nM, wrap_triples]
  rfl

/- ### Fixed-width 5-bit symbol codes for rotating queue scans -/

@[expose] def code5 (n : Fin 32) : List Bool :=
  [n.val % 2 == 1, (n.val / 2) % 2 == 1, (n.val / 4) % 2 == 1,
   (n.val / 8) % 2 == 1, (n.val / 16) % 2 == 1]

@[expose] def ofBits5 (b0 b1 b2 b3 b4 : Bool) : Fin 32 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
   8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

theorem ofBits5_code5 (n : Fin 32) :
    ofBits5 (n.val % 2 == 1) ((n.val / 2) % 2 == 1) ((n.val / 4) % 2 == 1)
      ((n.val / 8) % 2 == 1) ((n.val / 16) % 2 == 1) = n := by
  fin_cases n <;> rfl

theorem length_code5 (n : Fin 32) : (code5 n).length = 5 := rfl

inductive Buf5
  | b0 | b1 (x0 : Bool) | b2 (x0 x1 : Bool) | b3 (x0 x1 x2 : Bool) | b4 (x0 x1 x2 x3 : Bool)
  deriving DecidableEq, Fintype

@[expose] def Buf5.len : Buf5 → ℕ
  | .b0 => 0 | .b1 _ => 1 | .b2 _ _ => 2 | .b3 _ _ _ => 3 | .b4 _ _ _ _ => 4

@[expose] def feed5 {Q : Type} (mk : Buf5 → Q) (done : Fin 32 → Q × List Bool)
    (buf : Buf5) (b : Bool) : Q × List Bool :=
  match buf with
  | .b0 => (mk (.b1 b), [])
  | .b1 x0 => (mk (.b2 x0 b), [])
  | .b2 x0 x1 => (mk (.b3 x0 x1 b), [])
  | .b3 x0 x1 x2 => (mk (.b4 x0 x1 x2 b), [])
  | .b4 x0 x1 x2 x3 => done (ofBits5 x0 x1 x2 x3 b)

theorem scan_feed5 {Q : Type} {st : Q → Bool → Q × List Bool} {fi : Q → List Bool}
    (mk : Buf5 → Q) (done : Fin 32 → Q × List Bool)
    (h : ∀ buf b, st (mk buf) b = feed5 mk done buf b) (n : Fin 32) (rest : List Bool) :
    scan st fi (mk .b0) (code5 n ++ rest) = (done n).2 ++ scan st fi (done n).1 rest := by
  simp only [code5, List.cons_append, List.nil_append, scan, h, feed5, List.nil_append,
    ofBits5_code5]

/- ### Generic 5-bit rotating symbol-queue emitter (`RQMachine`) -/

inductive RQPhase (K nC : ℕ)
  | emit (k : Fin (K + 1))
  | ctrl (c : Fin nC)
  deriving DecidableEq, Fintype

abbrev RQSym (nD K nC : ℕ) := Fin nD ⊕ RQPhase K nC

structure RQMachine (nD K nC : ℕ) where
  hFit : nD + nC + (K + 1) ≤ 31
  coeff : Fin (K + 1) → Fin nD → ℕ
  const : Fin (K + 1) → ℕ
  afterEmit : Fin nC
  flagA : Fin nD
  flagB : Fin nD
  rewrite : RQSym nD K nC → RQSym nD K nC → RQSym nD K nC
  rewrite_inl : ∀ s d, rewrite s (.inl d) = .inl d
  pushData : Fin nD → Option (RQPhase K nC) → List (RQSym nD K nC)
  readsBit : Fin nC → Bool
  pushCtrl : Fin nC → Bool → Bool → List (RQSym nD K nC)
  onBit : Fin nC → Option Bool → List (RQSym nD K nC)
  maxPush : ℕ
  pushData_le : ∀ d mp, (pushData d mp).length ≤ maxPush
  pushCtrl_le : ∀ c a b, (pushCtrl c a b).length ≤ maxPush
  onBit_le : ∀ c ob, (onBit c ob).length ≤ maxPush

@[expose] def rqToFin {nD K nC : ℕ} (M : RQMachine nD K nC) : RQSym nD K nC → Fin 32
  | .inl d => ⟨d.val, by have := M.hFit; omega⟩
  | .inr (.ctrl c) => ⟨nD + c.val, by have := M.hFit; omega⟩
  | .inr (.emit k) => ⟨nD + nC + k.val, by have := M.hFit; omega⟩

@[expose] def rqOfFin {nD K nC : ℕ} (_M : RQMachine nD K nC) (n : Fin 32) :
    Option (RQSym nD K nC) :=
  if h1 : n.val < nD then
    some (.inl ⟨n.val, h1⟩)
  else if h2 : n.val < nD + nC then
    some (.inr (.ctrl ⟨n.val - nD, by omega⟩))
  else if h3 : n.val < nD + nC + (K + 1) then
    some (.inr (.emit ⟨n.val - (nD + nC), by omega⟩))
  else none

private theorem rqOfFin_toFin {nD K nC : ℕ} (M : RQMachine nD K nC) (s : RQSym nD K nC) :
    rqOfFin M (rqToFin M s) = some s := by
  rcases s with d | (k | c)
  · unfold rqOfFin rqToFin
    rw [dite_eq_left d.isLt]
  · unfold rqOfFin rqToFin
    have h1 : ¬ (nD + nC + k.val < nD) := by omega
    have h2 : ¬ (nD + nC + k.val < nD + nC) := by omega
    have h3 : nD + nC + k.val < nD + nC + (K + 1) := by omega
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
    congr 3; ext; dsimp only; omega
  · unfold rqOfFin rqToFin
    have h1 : ¬ (nD + c.val < nD) := by omega
    have h2 : nD + c.val < nD + nC := by omega
    rw [dite_eq_right h1, dite_eq_left h2]
    congr 3; ext; dsimp only; omega

private theorem rqOfFin_end {nD K nC : ℕ} (M : RQMachine nD K nC) : rqOfFin M 31 = none := by
  have h := M.hFit
  unfold rqOfFin
  rw [dite_eq_right (by change ¬ (31 < nD); omega),
      dite_eq_right (by change ¬ (31 < nD + nC); omega),
      dite_eq_right (by change ¬ (31 < nD + nC + (K + 1)); omega)]

private theorem rqToFin_ne_end {nD K nC : ℕ} (M : RQMachine nD K nC) (s : RQSym nD K nC) :
    rqToFin M s ≠ 31 := by
  intro h
  have hv := congrArg Fin.val h
  have hF := M.hFit
  rcases s with d | (k | c) <;> (dsimp [rqToFin] at hv; omega)

@[expose] def rqCode {nD K nC : ℕ} (M : RQMachine nD K nC) (s : RQSym nD K nC) : List Bool :=
  code5 (rqToFin M s)

@[expose] def rqSymMk {nD K nC : ℕ} : RQSym nD K nC → Option (RQPhase K nC)
  | .inr ph => some ph
  | .inl _ => none

@[expose] def rqMark {nD K nC : ℕ} : List (RQSym nD K nC) → Option (RQPhase K nC)
  | [] => none
  | .inr ph :: _ => some ph
  | .inl _ :: xs => rqMark xs

theorem rqMark_append {nD K nC : ℕ} (xs ys : List (RQSym nD K nC)) :
    rqMark (xs ++ ys) = (rqMark xs).or (rqMark ys) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => cases s <;> simp [rqMark, ih]

@[expose] def RQNoMk {nD K nC : ℕ} (xs : List (RQSym nD K nC)) : Prop :=
  ∀ s ∈ xs, ∀ ph, s ≠ .inr ph

theorem rqMark_of_noMk {nD K nC : ℕ} {xs : List (RQSym nD K nC)} (h : RQNoMk xs) :
    rqMark xs = none := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases s with
    | inr ph => exact absurd rfl (h _ List.mem_cons_self ph)
    | inl _ => exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem rqRewrite_of_noMk {nD K nC : ℕ} (M : RQMachine nD K nC) (s : RQSym nD K nC)
    {xs : List (RQSym nD K nC)} (h : RQNoMk xs) :
    xs.map (M.rewrite s) = xs := by
  refine (List.map_congr_left fun t ht => ?_).trans (List.map_id xs)
  cases t with
  | inr ph => exact absurd rfl (h _ ht ph)
  | inl d => exact M.rewrite_inl s d

private inductive RQTag (nD K : ℕ)
  | none
  | data (d : Fin nD) (k : Fin (K + 1))
  | close (k : Fin (K + 1))
  deriving DecidableEq, Fintype

private def rqTagWord {nD K nC : ℕ} (M : RQMachine nD K nC) : RQTag nD K → List Bool
  | .none => []
  | .data d k => List.replicate (2 * M.coeff k d) true
  | .close k => List.replicate (2 * M.const k) true ++ [false]

private def rqMaxEmit {nD K nC : ℕ} (M : RQMachine nD K nC) : ℕ :=
  Finset.univ.sup fun tag : RQTag nD K => (rqTagWord M tag).length

private theorem rqTagWord_le {nD K nC : ℕ} (M : RQMachine nD K nC) (tag : RQTag nD K) :
    (rqTagWord M tag).length ≤ rqMaxEmit M :=
  Finset.le_sup (f := fun t : RQTag nD K => (rqTagWord M t).length) (Finset.mem_univ tag)

private def rqTagOf {nD K nC : ℕ} (s : RQSym nD K nC)
    (mp : Option (RQPhase K nC)) : RQTag nD K :=
  match s, mp with
  | .inl d, some (.emit k) => .data d k
  | .inr (.emit k), _ => .close k
  | _, _ => .none

private def rqPushDirect {nD K nC : ℕ} (M : RQMachine nD K nC) (s : RQSym nD K nC)
    (mp : Option (RQPhase K nC)) (sawA sawB : Bool) : List (RQSym nD K nC) :=
  match s with
  | .inl d => M.pushData d mp
  | .inr (.emit k) =>
    [.inr (if h : k.val + 1 < K + 1 then .emit ⟨k.val + 1, h⟩ else .ctrl M.afterEmit)]
  | .inr (.ctrl c) => M.pushCtrl c sawA sawB

private theorem rqPushDirect_le {nD K nC : ℕ} (M : RQMachine nD K nC) (s : RQSym nD K nC)
    (mp : Option (RQPhase K nC)) (sawA sawB : Bool) :
    (rqPushDirect M s mp sawA sawB).length ≤ max 1 M.maxPush := by
  rcases s with d | (k | c)
  · exact (M.pushData_le d mp).trans (le_max_right _ _)
  · simp [rqPushDirect]
  · exact (M.pushCtrl_le c sawA sawB).trans (le_max_right _ _)

@[expose] def rqStep {nD K nC : ℕ} (M : RQMachine nD K nC) :
    List (RQSym nD K nC) × List Bool × List Bool →
      List (RQSym nD K nC) × List Bool × List Bool
  | ([], rem, out) => ([], rem, out)
  | (s :: rest, rem, out) =>
    let rest' := rest.map (M.rewrite s)
    match s with
    | .inr (.ctrl c) =>
      if M.readsBit c then
        match rem with
        | [] => (rest' ++ M.onBit c none, [], out)
        | b :: r => (rest' ++ M.onBit c (some b), r, out)
      else
        let sawA := rest.any (· == .inl M.flagA)
        let sawB := rest.any (· == .inl M.flagB)
        (rest' ++ M.pushCtrl c sawA sawB, rem, out)
    | .inr (.emit k) =>
      let next := if h : k.val + 1 < K + 1 then .emit ⟨k.val + 1, h⟩ else .ctrl M.afterEmit
      (rest' ++ [.inr next], rem, out ++ List.replicate (2 * M.const k) true ++ [false])
    | .inl d =>
      let mp := rqMark rest
      let em := match mp with
        | some (.emit k) => List.replicate (2 * M.coeff k d) true
        | _ => []
      (rest' ++ M.pushData d mp, rem, out ++ em)

@[expose] def rqFlat {nD K nC : ℕ} (M : RQMachine nD K nC)
    (st : List (RQSym nD K nC) × List Bool × List Bool) : List Bool :=
  st.1.flatMap (rqCode M) ++ code5 31 ++ delimit st.2.1 ++ st.2.2

theorem rqFlat_length {nD K nC : ℕ} (M : RQMachine nD K nC)
    (q : List (RQSym nD K nC)) (rem out : List Bool) :
    (rqFlat M (q, rem, out)).length = 5 * q.length + 5 + (2 * rem.length + 1) + out.length := by
  have hfl : ∀ l : List (RQSym nD K nC), (l.flatMap (rqCode M)).length = 5 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ l ih => simp [List.flatMap_cons, rqCode, length_code5, ih]; omega
  simp only [rqFlat, List.length_append, hfl, length_code5, length_delimit, Nat.add_assoc]

private inductive RQQ (nD K nC : ℕ)
  | front (buf : Buf5)
  | body (s : RQSym nD K nC) (mp : Option (RQPhase K nC)) (sawA sawB : Bool) (buf : Buf5)
  | popM (c : Fin nC)
  | popB (c : Fin nC)
  | remM (tag : RQTag nD K)
  | remB (tag : RQTag nD K)
  | copy (tag : RQTag nD K)
  deriving DecidableEq, Fintype

private def rqRaw {nD K nC : ℕ} (M : RQMachine nD K nC) :
    RQQ nD K nC → Bool → RQQ nD K nC × List Bool
  | .front buf, b => feed5 RQQ.front (fun n =>
      match rqOfFin M n with
      | none => (.remM .none, code5 31)
      | some s => (.body s none false false .b0, [])) buf b
  | .body s mp sawA sawB buf, b => feed5 (RQQ.body s mp sawA sawB) (fun n =>
      match rqOfFin M n with
      | none =>
        match s with
        | .inr (.ctrl c) =>
          if M.readsBit c then (.popM c, [])
          else (.remM .none, (M.pushCtrl c sawA sawB).flatMap (rqCode M) ++ code5 31)
        | _ =>
          (.remM (rqTagOf s mp),
            (rqPushDirect M s mp sawA sawB).flatMap (rqCode M) ++ code5 31)
      | some t =>
        (.body s (mp.or (rqSymMk t)) (sawA || t == .inl M.flagA) (sawB || t == .inl M.flagB) .b0,
          rqCode M (M.rewrite s t))) buf b
  | .popM c, true => (.popB c, [])
  | .popM c, false => (.copy .none, (M.onBit c none).flatMap (rqCode M) ++ code5 31 ++ [false])
  | .popB c, b => (.remM .none, (M.onBit c (some b)).flatMap (rqCode M) ++ code5 31)
  | .remM tag, true => (.remB tag, [true])
  | .remM tag, false => (.copy tag, [false])
  | .remB tag, b => (.remM tag, [b])
  | .copy tag, b => (.copy tag, [b])

private def rqFin {nD K nC : ℕ} (M : RQMachine nD K nC) : RQQ nD K nC → List Bool
  | .copy tag => rqTagWord M tag
  | _ => []

private theorem rqFlatMap_code_length {nD K nC : ℕ} (M : RQMachine nD K nC)
    (l : List (RQSym nD K nC)) : (l.flatMap (rqCode M)).length = 5 * l.length := by
  induction l with
  | nil => simp
  | cons _ l ih => simp [List.flatMap_cons, rqCode, length_code5, ih]; omega

private theorem rqScan_length_le {nD K nC : ℕ} (M : RQMachine nD K nC) (l : List Bool) :
    (scan (rqRaw M) (rqFin M) (.front .b0) l).length ≤
      l.length + (rqMaxEmit M + 5 * max 1 M.maxPush + 10) := by
  let C := rqMaxEmit M
  let P := 5 * max 1 M.maxPush
  let pot : RQQ nD K nC → ℕ
    | .front buf => C + P + 10 + buf.len
    | .body _ _ _ _ buf => C + P + 10 + buf.len
    | .popM _ => C + P + 6
    | .popB _ => C + P + 7
    | .remM _ => C
    | .remB _ => C
    | .copy _ => C
  apply scan_length_le (rqRaw M) (rqFin M) pot _ _ (.front .b0) l
  · intro q b
    cases q with
    | front buf =>
      cases buf <;> dsimp only [rqRaw, feed5, pot, Buf5.len]
      · simp
      · simp
      · simp
      · simp
      · cases rqOfFin M (ofBits5 _ _ _ _ b) with
        | none => simp only [length_code5]; omega
        | some s => simp only [List.length_nil]; omega
    | body s mp sawA sawB buf =>
      cases buf <;> dsimp only [rqRaw, feed5, pot, Buf5.len]
      · simp
      · simp
      · simp
      · simp
      · cases rqOfFin M (ofBits5 _ _ _ _ b) with
        | none =>
          rcases s with d | (k | c)
          · have hpl := rqPushDirect_le M (.inl d) mp sawA sawB
            simp only [List.length_append, rqFlatMap_code_length, length_code5]; omega
          · have hpl := rqPushDirect_le M (.inr (.emit k)) mp sawA sawB
            simp only [List.length_append, rqFlatMap_code_length, length_code5]; omega
          · by_cases hrb : M.readsBit c = true
            · simp only [hrb, ↓reduceIte, List.length_nil]; omega
            · have hpl := M.pushCtrl_le c sawA sawB
              simp only [hrb, Bool.false_eq_true, ↓reduceIte, List.length_append,
                rqFlatMap_code_length, length_code5]
              omega
        | some t => simp only [rqCode, length_code5]; omega
    | popM c =>
      cases b
      · have hpl := M.onBit_le c none
        dsimp only [rqRaw, pot]
        simp only [List.length_append, rqFlatMap_code_length, length_code5, List.length_singleton]
        omega
      · dsimp only [rqRaw, pot]; simp only [List.length_nil]; omega
    | popB c =>
      have hpl := M.onBit_le c (some b)
      dsimp only [rqRaw, pot]
      simp only [List.length_append, rqFlatMap_code_length, length_code5]
      omega
    | remM tag => cases b <;> (simp only [rqRaw, pot, List.length_singleton]; omega)
    | remB tag => simp only [rqRaw, pot, List.length_singleton]; omega
    | copy tag => simp only [rqRaw, pot, List.length_singleton]; omega
  · intro q
    cases q with
    | copy tag => exact rqTagWord_le M tag
    | _ => simp [rqFin, pot]

private theorem rqScan_copy {nD K nC : ℕ} (M : RQMachine nD K nC) (tag : RQTag nD K)
    (out : List Bool) :
    scan (rqRaw M) (rqFin M) (.copy tag) out = out ++ rqTagWord M tag := by
  induction out with
  | nil => rfl
  | cons b out ih => simp [scan, rqRaw, ih]

private theorem rqScan_remM {nD K nC : ℕ} (M : RQMachine nD K nC) (tag : RQTag nD K)
    (rem out : List Bool) :
    scan (rqRaw M) (rqFin M) (.remM tag) (delimit rem ++ out) =
      delimit rem ++ (out ++ rqTagWord M tag) := by
  induction rem with
  | nil => simp [delimit, scan, rqRaw, rqScan_copy]
  | cons b rem ih => simp [delimit, scan, rqRaw, ih]

private theorem rqScan_body {nD K nC : ℕ} (M : RQMachine nD K nC) (s : RQSym nD K nC)
    (mp : Option (RQPhase K nC)) (sawA sawB : Bool)
    (rest : List (RQSym nD K nC)) (rem out : List Bool) :
    scan (rqRaw M) (rqFin M) (.body s mp sawA sawB .b0)
        (rest.flatMap (rqCode M) ++ code5 31 ++ delimit rem ++ out) =
      (rest.map (M.rewrite s)).flatMap (rqCode M) ++
        match s with
        | .inr (.ctrl c) =>
          if M.readsBit c then
            match rem with
            | [] => (M.onBit c none).flatMap (rqCode M) ++ code5 31 ++ delimit [] ++ out
            | b :: r => (M.onBit c (some b)).flatMap (rqCode M) ++ code5 31 ++ delimit r ++ out
          else
            (M.pushCtrl c (sawA || rest.any (· == .inl M.flagA))
              (sawB || rest.any (· == .inl M.flagB))).flatMap (rqCode M) ++
              code5 31 ++ delimit rem ++ out
        | _ =>
          (rqPushDirect M s (mp.or (rqMark rest))
            (sawA || rest.any (· == .inl M.flagA))
            (sawB || rest.any (· == .inl M.flagB))).flatMap (rqCode M) ++
            code5 31 ++ delimit rem ++
            (out ++ rqTagWord M (rqTagOf s (mp.or (rqMark rest)))) := by
  let doneB (mp : Option (RQPhase K nC)) (sawA sawB : Bool) :
      Fin 32 → RQQ nD K nC × List Bool := fun n =>
    match rqOfFin M n with
    | none =>
      match s with
      | .inr (.ctrl c) =>
        if M.readsBit c then (.popM c, [])
        else (.remM .none, (M.pushCtrl c sawA sawB).flatMap (rqCode M) ++ code5 31)
      | _ =>
        (.remM (rqTagOf s mp),
          (rqPushDirect M s mp sawA sawB).flatMap (rqCode M) ++ code5 31)
    | some t =>
      (.body s (mp.or (rqSymMk t)) (sawA || t == .inl M.flagA) (sawB || t == .inl M.flagB) .b0,
        rqCode M (M.rewrite s t))
  induction rest generalizing mp sawA sawB with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.map_nil, rqMark, Option.or_none,
      List.any_nil, Bool.or_false, List.append_assoc]
    rw [scan_feed5 (mk := RQQ.body s mp sawA sawB) (done := doneB mp sawA sawB) (fun _ _ => rfl)]
    dsimp only [doneB]
    rw [rqOfFin_end]
    dsimp only
    rcases s with d | (k | c)
    · simp [rqScan_remM, List.append_assoc]
    · simp [rqScan_remM, List.append_assoc]
    · by_cases hrb : M.readsBit c = true
      · simp only [hrb, ↓reduceIte, List.nil_append]
        cases rem with
        | nil => simp [delimit, scan, rqRaw, rqScan_copy, rqTagWord, List.append_assoc]
        | cons b r => simp [delimit, scan, rqRaw, rqScan_remM, rqTagWord, List.append_assoc]
      · simp [hrb, rqScan_remM, rqTagWord, List.append_assoc]
  | cons t rest ih =>
    simp only [List.flatMap_cons, List.append_assoc, rqCode]
    rw [scan_feed5 (mk := RQQ.body s mp sawA sawB) (done := doneB mp sawA sawB) (fun _ _ => rfl)]
    dsimp only [doneB]
    rw [rqOfFin_toFin]
    dsimp only
    have ih' := ih (mp.or (rqSymMk t)) (sawA || t == .inl M.flagA) (sawB || t == .inl M.flagB)
    simp only [List.append_assoc] at ih'
    rw [ih']
    have hmk : (mp.or (rqSymMk t)).or (rqMark rest) = mp.or (rqMark (t :: rest)) := by
      cases t <;> cases mp <;> simp [rqSymMk, rqMark]
    have hA : ((sawA || (t == .inl M.flagA)) || rest.any (· == .inl M.flagA)) =
        (sawA || (t :: rest).any (· == .inl M.flagA)) := by
      simp [List.any_cons, Bool.or_assoc]
    have hB : ((sawB || (t == .inl M.flagB)) || rest.any (· == .inl M.flagB)) =
        (sawB || (t :: rest).any (· == .inl M.flagB)) := by
      simp [List.any_cons, Bool.or_assoc]
    rw [hmk, hA, hB]
    simp [rqCode]

private theorem rqScan_flat {nD K nC : ℕ} (M : RQMachine nD K nC)
    (st : List (RQSym nD K nC) × List Bool × List Bool) :
    scan (rqRaw M) (rqFin M) (.front .b0) (rqFlat M st) = rqFlat M (rqStep M st) := by
  let doneF : Fin 32 → RQQ nD K nC × List Bool := fun n =>
    match rqOfFin M n with
    | none => (.remM .none, code5 31)
    | some s => (.body s none false false .b0, [])
  obtain ⟨q, rem, out⟩ := st
  cases q with
  | nil =>
    simp only [rqFlat, List.flatMap_nil, List.nil_append, rqStep, List.append_assoc]
    rw [scan_feed5 (mk := RQQ.front) (done := doneF) (fun _ _ => rfl)]
    simp [doneF, rqOfFin_end, rqScan_remM, rqTagWord]
  | cons s rest =>
    simp only [rqFlat, List.flatMap_cons, List.append_assoc, rqCode]
    rw [scan_feed5 (mk := RQQ.front) (done := doneF) (fun _ _ => rfl)]
    dsimp only [doneF]
    rw [rqOfFin_toFin]
    dsimp only
    have hb := rqScan_body M s none false false rest rem out
    simp only [Option.none_or, Bool.false_or, List.append_assoc] at hb
    rw [hb]
    rcases s with d | (k | c)
    · simp only [rqStep, rqPushDirect, rqTagOf, List.flatMap_append, List.append_assoc]
      cases rqMark rest with
      | none => simp [rqTagWord]
      | some ph => cases ph <;> simp [rqTagWord]
    · simp [rqStep, rqPushDirect, rqTagOf, rqTagWord, List.flatMap_append, List.append_assoc]
    · by_cases hrb : M.readsBit c = true
      · simp only [rqStep, hrb, ↓reduceIte]
        cases rem <;> simp [List.flatMap_append, List.append_assoc]
      · simp [rqStep, hrb, List.flatMap_append, List.append_assoc]

private theorem rqScan_iter_flat {nD K nC : ℕ} (M : RQMachine nD K nC) (t : ℕ)
    (st : List (RQSym nD K nC) × List Bool × List Bool) :
    (scan (rqRaw M) (rqFin M) (.front .b0))^[t] (rqFlat M st) = rqFlat M ((rqStep M)^[t] st) := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rqScan_flat, ih]

/- ### Generic `rqStep` rotation and emission theorems -/

theorem rqStep_halted {nD K nC : ℕ} (M : RQMachine nD K nC)
    (hId : ∀ d, M.pushData d none = [.inl d])
    (t : ℕ) {q : List (RQSym nD K nC)} (hq : RQNoMk q) (rem out : List Bool) :
    ∃ q', RQNoMk q' ∧ (rqStep M)^[t] (q, rem, out) = (q', rem, out) := by
  induction t generalizing q with
  | zero => exact ⟨q, hq, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases q with
    | nil => exact ih hq
    | cons s rest =>
      have hr : RQNoMk rest := fun u hu => hq u (List.mem_cons_of_mem _ hu)
      cases s with
      | inr ph => exact absurd rfl (hq _ List.mem_cons_self ph)
      | inl d =>
        have hstep : rqStep M (.inl d :: rest, rem, out) = (rest ++ [.inl d], rem, out) := by
          simp [rqStep, rqRewrite_of_noMk M _ hr, rqMark_of_noMk hr, hId]
        rw [hstep]
        refine ih fun u hu => ?_
        rcases List.mem_append.mp hu with hu | hu
        · exact hr u hu
        · rw [List.mem_singleton.mp hu]; intro ph h; cases h

theorem rqStep_rot {nD K nC : ℕ} (M : RQMachine nD K nC) (ph : RQPhase K nC) :
    ∀ (xs ys : List (RQSym nD K nC)) (rem out : List Bool),
      RQNoMk xs → RQNoMk ys →
      (∀ d, .inl d ∈ xs → M.rewrite (.inl d) (.inr ph) = .inr ph) →
      (∀ d, .inl d ∈ xs → RQNoMk (M.pushData d (some ph))) →
      (rqStep M)^[xs.length] (xs ++ .inr ph :: ys, rem, out) =
        (.inr ph :: (ys ++ xs.flatMap fun s => match s with
            | .inl d => M.pushData d (some ph)
            | .inr _ => []),
          rem,
          out ++ xs.flatMap fun s => match s with
            | .inl d => match ph with
              | .emit k => List.replicate (2 * M.coeff k d) true
              | .ctrl _ => []
            | .inr _ => [])
  | [], ys, rem, out, _, _, _, _ => by simp
  | s :: xs, ys, rem, out, hxs, hys, hrw, hnm => by
    cases s with
    | inr ph' => exact absurd rfl (hxs _ List.mem_cons_self ph')
    | inl d =>
      have hxs' : RQNoMk xs := fun u hu => hxs u (List.mem_cons_of_mem _ hu)
      have hrw' : ∀ d', .inl d' ∈ xs → M.rewrite (.inl d') (.inr ph) = .inr ph :=
        fun d' hd' => hrw d' (List.mem_cons_of_mem _ hd')
      have hnm' : ∀ d', .inl d' ∈ xs → RQNoMk (M.pushData d' (some ph)) :=
        fun d' hd' => hnm d' (List.mem_cons_of_mem _ hd')
      have hmk : rqMark (xs ++ .inr ph :: ys) = some ph := by
        rw [rqMark_append, rqMark_of_noMk hxs']; rfl
      have hmap : (xs ++ .inr ph :: ys).map (M.rewrite (.inl d)) = xs ++ .inr ph :: ys := by
        rw [List.map_append, rqRewrite_of_noMk M _ hxs', List.map_cons,
          hrw d List.mem_cons_self, rqRewrite_of_noMk M _ hys]
      have hstep : rqStep M (.inl d :: (xs ++ .inr ph :: ys), rem, out) =
          (xs ++ .inr ph :: (ys ++ M.pushData d (some ph)), rem,
            out ++ match ph with
              | .emit k => List.replicate (2 * M.coeff k d) true
              | .ctrl _ => []) := by
        cases ph <;> simp [rqStep, hmap, hmk, List.append_assoc]
      have hys' : RQNoMk (ys ++ M.pushData d (some ph)) := fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hys u hu
        · exact hnm d List.mem_cons_self u hu
      simp only [List.cons_append, List.length_cons, Function.iterate_succ_apply]
      rw [hstep, rqStep_rot M ph xs (ys ++ M.pushData d (some ph)) rem _ hxs' hys' hrw' hnm']
      simp [List.flatMap_cons, List.append_assoc]

theorem rqStep_rot_ctrl {nD K nC : ℕ} (M : RQMachine nD K nC) (c : Fin nC)
    (xs ys : List (RQSym nD K nC)) (rem out : List Bool) (hxs : RQNoMk xs) (hys : RQNoMk ys)
    (hrw : ∀ d, .inl d ∈ xs → M.rewrite (.inl d) (.inr (.ctrl c)) = .inr (.ctrl c))
    (hnm : ∀ d, .inl d ∈ xs → RQNoMk (M.pushData d (some (.ctrl c)))) :
    (rqStep M)^[xs.length] (xs ++ .inr (.ctrl c) :: ys, rem, out) =
      (.inr (.ctrl c) :: (ys ++ xs.flatMap fun s => match s with
        | .inl d => M.pushData d (some (.ctrl c)) | .inr _ => []), rem, out) := by
  have hr := rqStep_rot M (.ctrl c) xs ys rem out hxs hys hrw hnm
  have he : (xs.flatMap fun s => match s with
      | .inl _ => ([] : List Bool) | .inr _ => []) = [] := by
    induction xs with | nil => rfl | cons s l _ => cases s <;> simp
  simpa [he] using hr

theorem rqFlatMap_id {nD K nC : ℕ} {f : Fin nD → List (RQSym nD K nC)}
    (hf : ∀ d, f d = [.inl d]) {l : List (RQSym nD K nC)} (hl : RQNoMk l) :
    (l.flatMap fun s => match s with | .inl d => f d | .inr _ => []) = l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | inr ph => exact absurd rfl (hl _ List.mem_cons_self ph)
    | inl d =>
      rw [List.flatMap_cons]; dsimp only
      rw [hf d, List.singleton_append, ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]

theorem rqStep_emitAll {nD K nC : ℕ} (M : RQMachine nD K nC)
    (hRwEmit : ∀ d (k : Fin (K + 1)), M.rewrite (.inl d) (.inr (.emit k)) = .inr (.emit k))
    (hPushEmit : ∀ d (k : Fin (K + 1)), M.pushData d (some (.emit k)) = [.inl d])
    {xs : List (RQSym nD K nC)} (hxs : RQNoMk xs) (rem out : List Bool) :
    (rqStep M)^[(K + 1) * (xs.length + 1)] (xs ++ [.inr (.emit 0)], rem, out) =
      (xs ++ [.inr (.ctrl M.afterEmit)], rem,
        out ++ (List.finRange (K + 1)).flatMap fun k =>
          uNum ((∑ d : Fin nD, M.coeff k d * xs.count (.inl d)) + M.const k)) := by
  have hsum : ∀ (k : Fin (K + 1)) (l : List (RQSym nD K nC)), RQNoMk l →
      (l.flatMap fun s => match s with
        | .inl d => List.replicate (2 * M.coeff k d) true
        | .inr _ => []) =
      List.replicate (2 * ∑ d : Fin nD, M.coeff k d * l.count (.inl d)) true := by
    intro k l
    induction l with
    | nil => intro _; simp
    | cons s l ih =>
      intro hl
      cases s with
      | inr ph => exact absurd rfl (hl _ List.mem_cons_self ph)
      | inl d0 =>
        have hl' : RQNoMk l := fun u hu => hl u (List.mem_cons_of_mem _ hu)
        rw [List.flatMap_cons, ih hl', ← List.replicate_add]
        congr 1
        have hcnt : ∀ d : Fin nD,
            M.coeff k d * ((Sum.inl d0 : RQSym nD K nC) :: l).count (.inl d) =
              (if d = d0 then M.coeff k d0 else 0) + M.coeff k d * l.count (.inl d) := by
          intro d
          by_cases hd : d = d0
          · subst hd; simp [List.count_cons_self]; ring
          · have hne : (Sum.inl d0 : RQSym nD K nC) ≠ .inl d := by
              intro h; exact hd (Sum.inl.inj h).symm
            simp [hd, List.count_cons_of_ne hne]
        have hs : (∑ d : Fin nD,
            M.coeff k d * ((Sum.inl d0 : RQSym nD K nC) :: l).count (.inl d)) =
            M.coeff k d0 + ∑ d : Fin nD, M.coeff k d * l.count (.inl d) := by
          simp_rw [hcnt, Finset.sum_add_distrib]
          simp
        rw [hs]; ring
  have hfrom : ∀ (r : ℕ) (hr : r ≤ K + 1) (out : List Bool),
      (rqStep M)^[(K + 1 - r) * (xs.length + 1)]
          (xs ++ [if h : r < K + 1 then .inr (.emit ⟨r, h⟩) else .inr (.ctrl M.afterEmit)],
            rem, out) =
        (xs ++ [.inr (.ctrl M.afterEmit)], rem,
          out ++ ((List.finRange (K + 1)).drop r).flatMap fun k =>
            uNum ((∑ d : Fin nD, M.coeff k d * xs.count (.inl d)) + M.const k)) := by
    intro r
    induction hrem : K + 1 - r generalizing r with
    | zero =>
      intro hr out
      have hr_eq : r = K + 1 := by omega
      subst hr_eq
      rw [List.drop_eq_nil_of_le (by simp)]
      simp
    | succ d ih =>
      intro hr out
      have hlt : r < K + 1 := by omega
      rw [dite_eq_left hlt]
      let k : Fin (K + 1) := ⟨r, hlt⟩
      have hrot := rqStep_rot M (.emit k) xs [] rem out hxs (fun _ h => by cases h)
        (fun d _ => hRwEmit d k)
        (fun d _ u hu => by rw [hPushEmit, List.mem_singleton] at hu; subst hu; intro ph h; cases h)
      have hmapId : (xs.flatMap fun s => match s with
          | .inl d => M.pushData d (some (.emit k))
          | .inr _ => []) = xs := rqFlatMap_id (fun d => hPushEmit d k) hxs
      rw [hmapId, hsum k xs hxs] at hrot
      simp only [List.nil_append] at hrot
      have h2 : rqStep M (.inr (.emit k) :: xs, rem,
            out ++ List.replicate (2 * ∑ d : Fin nD, M.coeff k d * xs.count (.inl d)) true) =
          (xs ++ [if h : r + 1 < K + 1 then .inr (.emit ⟨r + 1, h⟩) else .inr (.ctrl M.afterEmit)],
            rem, out ++ uNum ((∑ d : Fin nD, M.coeff k d * xs.count (.inl d)) + M.const k)) := by
        simp only [rqStep, rqRewrite_of_noMk M _ hxs, uNum]
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · dsimp only; split_ifs <;> rfl
        · dsimp only
          rw [List.append_assoc, List.append_assoc]
          congr 1
          rw [← List.append_assoc, ← List.replicate_add]
          congr 2; ring
      have hsteps : (d + 1) * (xs.length + 1) = d * (xs.length + 1) + (1 + xs.length) := by ring
      rw [hsteps, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
        hrot, h2]
      have htail := ih (r + 1) (by omega) (by omega)
        (out ++ uNum ((∑ d : Fin nD, M.coeff k d * xs.count (.inl d)) + M.const k))
      rw [htail, List.append_assoc]
      congr 2
      have hdrop : (List.finRange (K + 1)).drop r = k :: (List.finRange (K + 1)).drop (r + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp [k]
      rw [hdrop, List.flatMap_cons]
  simpa using hfrom 0 (Nat.zero_le _) out

/- ### Generic `rqInit`, `rqExtract`, and `rqRun` -/

private def rqInitStep {nD K nC B : ℕ} (M : RQMachine nD K nC) (blockSyms : Fin B → List (Fin nD)) :
    Option (Fin B) → Bool → Option (Fin B) × List Bool
  | some i, true => (some i, (blockSyms i).flatMap fun d => rqCode M (.inl d))
  | some i, false =>
    if h : i.val + 1 < B then (some ⟨i.val + 1, h⟩, [])
    else (none, code5 31)
  | none, b => (none, [true, b])

private def rqInitFin {B : ℕ} : Option (Fin B) → List Bool
  | none => [false]
  | some _ => []

def rqInit {nD K nC B : ℕ} (M : RQMachine nD K nC) (hB : 0 < B)
    (blockSyms : Fin B → List (Fin nD)) (startCtrl : Fin nC) (x : List Bool) : List Bool :=
  prependConst (rqCode M (.inr (.ctrl startCtrl)))
    (scan (rqInitStep M blockSyms) rqInitFin (some ⟨0, hB⟩) x)

theorem isPolyTime_rqInit {nD K nC B : ℕ} (M : RQMachine nD K nC) (hB : 0 < B)
    (blockSyms : Fin B → List (Fin nD)) (startCtrl : Fin nC) :
    IsPolyTime (rqInit M hB blockSyms startCtrl) :=
  (polyScan _ _ _).comp (isPolyTime_prependConst _)

private theorem rqInit_delimit {nD K nC B : ℕ} (M : RQMachine nD K nC)
    (blockSyms : Fin B → List (Fin nD)) (rem : List Bool) :
    scan (rqInitStep M blockSyms) rqInitFin none rem = delimit rem := by
  induction rem with
  | nil => rfl
  | cons b rem ih => simp [delimit, scan, rqInitStep, ih]

private theorem rqInit_block {nD K nC B : ℕ} (M : RQMachine nD K nC)
    (blockSyms : Fin B → List (Fin nD)) (i : Fin B) (c : ℕ) (r : List Bool) :
    scan (rqInitStep M blockSyms) rqInitFin (some i) (List.replicate c true ++ false :: r) =
      ((List.replicate c ()).flatMap fun _ => (blockSyms i).map Sum.inl).flatMap (rqCode M) ++
        if h : i.val + 1 < B then
          scan (rqInitStep M blockSyms) rqInitFin (some ⟨i.val + 1, h⟩) r
        else code5 31 ++ delimit r := by
  induction c with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.flatMap_nil, scan, rqInitStep]
    split_ifs <;> simp [rqInit_delimit]
  | succ c ih =>
    simp only [List.replicate_succ, List.cons_append, scan, rqInitStep, ih, List.flatMap_cons,
      List.flatMap_append, List.flatMap_map, List.append_assoc]

theorem rqInit_eq2 {nD K nC : ℕ} (M : RQMachine nD K nC) (blockSyms : Fin 2 → List (Fin nD))
    (startCtrl : Fin nC) (c0 c1 : ℕ) (rem : List Bool) :
    rqInit M (by omega) blockSyms startCtrl
        (List.replicate c0 true ++ false :: (List.replicate c1 true ++ false :: rem)) =
      rqFlat M (.inr (.ctrl startCtrl) ::
        (((List.replicate c0 ()).flatMap fun _ => (blockSyms 0).map Sum.inl) ++
         ((List.replicate c1 ()).flatMap fun _ => (blockSyms 1).map Sum.inl)), rem, []) := by
  unfold rqInit
  rw [prependConst_eq, rqInit_block M blockSyms ⟨0, by omega⟩ c0]
  dsimp only
  rw [dite_eq_left (by omega : 0 + 1 < 2), rqInit_block M blockSyms ⟨1, by omega⟩ c1]
  simp [rqFlat, List.flatMap_cons, List.flatMap_append, List.append_assoc]

theorem rqInit_eq3 {nD K nC : ℕ} (M : RQMachine nD K nC) (blockSyms : Fin 3 → List (Fin nD))
    (startCtrl : Fin nC) (c0 c1 c2 : ℕ) (rem : List Bool) :
    rqInit M (by omega) blockSyms startCtrl
        (List.replicate c0 true ++ false ::
          (List.replicate c1 true ++ false :: (List.replicate c2 true ++ false :: rem))) =
      rqFlat M (.inr (.ctrl startCtrl) ::
        (((List.replicate c0 ()).flatMap fun _ => (blockSyms 0).map Sum.inl) ++
         ((List.replicate c1 ()).flatMap fun _ => (blockSyms 1).map Sum.inl) ++
         ((List.replicate c2 ()).flatMap fun _ => (blockSyms 2).map Sum.inl)), rem, []) := by
  unfold rqInit
  rw [prependConst_eq, rqInit_block M blockSyms ⟨0, by omega⟩ c0]
  dsimp only
  rw [dite_eq_left (by omega : 0 + 1 < 3), rqInit_block M blockSyms ⟨1, by omega⟩ c1]
  dsimp only
  rw [dite_eq_left (by omega : 1 + 1 < 3), rqInit_block M blockSyms ⟨2, by omega⟩ c2]
  simp [rqFlat, List.flatMap_cons, List.flatMap_append, List.append_assoc]

private inductive RQExtQ | sym (buf : Buf5) | remM | remB | out
  deriving DecidableEq, Fintype

private def rqExtStep : RQExtQ → Bool → RQExtQ × List Bool
  | .sym buf, b =>
    feed5 RQExtQ.sym (fun n => if n = 31 then (.remM, []) else (.sym .b0, [])) buf b
  | .remM, true => (.remB, [])
  | .remM, false => (.out, [])
  | .remB, _ => (.remM, [])
  | .out, b => (.out, [b])

private def rqExtract : List Bool → List Bool := scan rqExtStep (fun _ => []) (.sym .b0)

private theorem isPolyTime_rqExtract : IsPolyTime rqExtract := polyScan _ _ _

private theorem rqExtract_rqFlat {nD K nC : ℕ} (M : RQMachine nD K nC)
    (q : List (RQSym nD K nC)) (rem out : List Bool) :
    rqExtract (rqFlat M (q, rem, out)) = out := by
  have hout : ∀ y, scan rqExtStep (fun _ => []) .out y = y := fun y => by
    induction y with
    | nil => rfl
    | cons b y ih => simp [scan, rqExtStep, ih]
  have hrem : ∀ r, scan rqExtStep (fun _ => []) .remM (delimit r ++ out) = out := fun r => by
    induction r with
    | nil => simp [delimit, scan, rqExtStep, hout]
    | cons b r ih => simp [delimit, scan, rqExtStep, ih]
  unfold rqExtract rqFlat
  induction q with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.append_assoc]
    rw [scan_feed5 (mk := RQExtQ.sym)
      (done := fun n => if n = 31 then (.remM, []) else (.sym .b0, [])) (fun _ _ => rfl)]
    simp [hrem]
  | cons s q ih =>
    simp only [List.flatMap_cons, List.append_assoc, rqCode]
    rw [scan_feed5 (mk := RQExtQ.sym)
      (done := fun n => if n = 31 then (.remM, []) else (.sym .b0, [])) (fun _ _ => rfl)]
    simp only [rqToFin_ne_end M s, ↓reduceIte, List.nil_append]
    simpa [List.append_assoc] using ih

def rqRun {nD K nC : ℕ} (M : RQMachine nD K nC) (init : List Bool → List Bool) :
    List Bool → List Bool :=
  runPadded 2 (rqRaw M) (rqFin M) (.front .b0) init rqExtract

theorem isPolyTime_rqRun {nD K nC : ℕ} (M : RQMachine nD K nC)
    {init : List Bool → List Bool} (hi : IsPolyTime init) :
    IsPolyTime (rqRun M init) :=
  isPolyTime_runPadded 2 (rqRaw M) (rqFin M) (.front .b0) hi isPolyTime_rqExtract
    (rqMaxEmit M + 5 * max 1 M.maxPush + 10) (rqScan_length_le M)

theorem rqRun_eq {nD K nC : ℕ} (M : RQMachine nD K nC) (init : List Bool → List Bool)
    (x : List Bool) (st₀ : List (RQSym nD K nC) × List Bool × List Bool)
    (hinit : init x = rqFlat M st₀)
    (hId : ∀ d, M.pushData d none = [.inl d])
    (t : ℕ) (qf : List (RQSym nD K nC)) (remf outf : List Bool)
    (hqf : RQNoMk qf)
    (hrun : (rqStep M)^[t] st₀ = (qf, remf, outf))
    (ht : t ≤ 3 * (rqFlat M st₀).length ^ 4 + 1) :
    rqRun M init x = outf := by
  unfold rqRun
  rw [runPadded_eq, hinit, rqScan_iter_flat]
  have hpad : ((rqFlat M st₀).length + 7) ^ 4 ≤ (padN 2 (rqFlat M st₀)).length := by
    simpa using padN_length_ge 2 (rqFlat M st₀)
  have htle : t ≤ 3 * (padN 2 (rqFlat M st₀)).length + 1 := by
    have : (rqFlat M st₀).length ^ 4 ≤ ((rqFlat M st₀).length + 7) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le htle
  rw [hr, Nat.add_comm t r, Function.iterate_add_apply, hrun]
  obtain ⟨q', _, hhalt⟩ := rqStep_halted M hId r hqf remf outf
  rw [hhalt, rqExtract_rqFlat]

/- ### Two-level affine unary emitter (`gridEmit`) and unary multiplication (`mulUnary`) -/

@[expose] def gridOut {K : ℕ} (spec : Fin (K + 1) → ℕ × ℕ × ℕ)
    (A_init A_steps B_steps : ℕ) : List Bool :=
  (List.range A_steps).flatMap fun i =>
    (List.range B_steps).flatMap fun j =>
      (List.finRange (K + 1)).flatMap fun k =>
        uNum ((spec k).1 * (A_init + i) + (spec k).2.1 * j + (spec k).2.2)

private def gridMachine {K : ℕ} (hK : K < 20) (spec : Fin (K + 1) → ℕ × ℕ × ℕ) :
    RQMachine 4 K 6 where
  hFit := by omega
  coeff k d := match d with | 0 => (spec k).1 | 2 => (spec k).2.1 | _ => 0
  const k := (spec k).2.2
  afterEmit := 2
  flagA := 1
  flagB := 3
  rewrite s t := match s, t with
    | .inl 3, .inr (.ctrl 2) => .inr (.ctrl 3)
    | .inl 1, .inr (.ctrl 5) => .inr (.ctrl 0)
    | _, t => t
  rewrite_inl s d := by cases s with | inl v => fin_cases v <;> rfl | inr _ => rfl
  pushData d mp := match d, mp with
    | 3, some (.ctrl 2) => [.inl 2]
    | 1, some (.ctrl 5) => [.inl 0]
    | 2, some (.ctrl 4) => [.inl 3]
    | d, _ => [.inl d]
  readsBit _ := false
  pushCtrl c sawA sawB := match c with
    | 0 => if sawA then [.inr (.ctrl 1)] else []
    | 1 => if sawB then [.inr (.emit 0)] else []
    | 3 => if sawB then [.inr (.emit 0)] else [.inr (.ctrl 4)]
    | 4 => [.inr (.ctrl 5)]
    | _ => []
  onBit _ _ := []
  maxPush := 1
  pushData_le d mp := by
    fin_cases d <;> cases mp with
    | none => simp
    | some ph => cases ph with | emit _ => simp | ctrl c => fin_cases c <;> simp
  pushCtrl_le c a b := by fin_cases c <;> cases a <;> cases b <;> simp
  onBit_le _ _ := by simp

private theorem grid_rot_inc {K : ℕ} (hK : K < 20) (spec : Fin (K + 1) → ℕ × ℕ × ℕ)
    (src dst : Fin 4) (incC nextC : Fin 6)
    (hspec : (src = 3 ∧ dst = 2 ∧ incC = 2 ∧ nextC = 3) ∨
             (src = 1 ∧ dst = 0 ∧ incC = 5 ∧ nextC = 0))
    {xs : List (RQSym 4 K 6)} (hxs : RQNoMk xs) (hmem : .inl src ∈ xs) (out : List Bool) :
    ∃ xs', RQNoMk xs' ∧ xs'.length = xs.length ∧
      (∀ d : Fin 4, d ≠ src → d ≠ dst → xs'.count (.inl d) = xs.count (.inl d)) ∧
      xs'.count (.inl dst) = xs.count (.inl dst) + 1 ∧
      xs'.count (.inl src) + 1 = xs.count (.inl src) ∧
      (rqStep (gridMachine hK spec))^[xs.length] (xs ++ [.inr (.ctrl incC)], [], out) =
        (.inr (.ctrl nextC) :: xs', [], out) := by
  let M := gridMachine hK spec
  have hsplit : ∀ l : List (RQSym 4 K 6), .inl src ∈ l →
      ∃ l₁ l₂, l = l₁ ++ .inl src :: l₂ ∧ .inl src ∉ l₁ := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons s l ih =>
      intro h
      by_cases hs : s = .inl src
      · subst hs; exact ⟨[], l, rfl, by simp⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl hs
        · obtain ⟨l₁, l₂, rfl, hnot⟩ := ih h
          exact ⟨s :: l₁, l₂, rfl, by simp [Ne.symm hs, hnot]⟩
  obtain ⟨l₁, l₂, rfl, hnot⟩ := hsplit xs hmem
  have hl₁ : RQNoMk l₁ := fun u hu => hxs u (List.mem_append_left _ hu)
  have hl₂ : RQNoMk l₂ := fun u hu => hxs u (List.mem_append_right _ (List.mem_cons_of_mem _ hu))
  have hrot1 : ∀ (a b : List (RQSym 4 K 6)), RQNoMk a → RQNoMk b → .inl src ∉ a →
      (rqStep M)^[a.length] (a ++ .inl src :: (l₂ ++ .inr (.ctrl incC) :: b), [], out) =
        (.inl src :: (l₂ ++ .inr (.ctrl incC) :: (b ++ a)), [], out) := by
    intro a
    induction a with
    | nil => intro b _ _ _; simp
    | cons s a ih =>
      intro b ha hb hna
      cases s with
      | inr ph => exact absurd rfl (ha _ List.mem_cons_self ph)
      | inl d =>
        have hdne : d ≠ src := fun h => hna (h ▸ List.mem_cons_self)
        have ha' : RQNoMk a := fun u hu => ha u (List.mem_cons_of_mem _ hu)
        have hna' : .inl src ∉ a := fun h => hna (List.mem_cons_of_mem _ h)
        have hmk : rqMark (a ++ .inl src :: (l₂ ++ .inr (.ctrl incC) :: b)) =
            some (.ctrl incC) := by
          rw [rqMark_append, rqMark_of_noMk ha', Option.none_or]
          simp [rqMark, rqMark_append, rqMark_of_noMk hl₂]
        have hrw : (a ++ .inl src :: (l₂ ++ .inr (.ctrl incC) :: b)).map (M.rewrite (.inl d)) =
            a ++ .inl src :: (l₂ ++ .inr (.ctrl incC) :: b) := by
          rw [List.map_append, rqRewrite_of_noMk M _ ha', List.map_cons, List.map_append,
            rqRewrite_of_noMk M _ hl₂, List.map_cons, rqRewrite_of_noMk M _ hb]
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
            fin_cases d <;> first | exact absurd rfl hdne | rfl
        have hpd : M.pushData d (some (.ctrl incC)) = [.inl d] := by
          rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
            fin_cases d <;> first | exact absurd rfl hdne | rfl
        have hstep : rqStep M
            (.inl d :: (a ++ .inl src :: (l₂ ++ .inr (.ctrl incC) :: b)), [], out) =
            (a ++ .inl src :: (l₂ ++ .inr (.ctrl incC) :: (b ++ [.inl d])), [], out) := by
          unfold rqStep; dsimp only; rw [hrw, hmk, hpd]; simp [List.append_assoc]
        have hb' : RQNoMk (b ++ [.inl d]) := fun u hu => by
          rcases List.mem_append.mp hu with hu | hu
          · exact hb u hu
          · rw [List.mem_singleton.mp hu]; intro ph h; cases h
        simp only [List.cons_append, List.length_cons, Function.iterate_succ_apply]
        have hrec := ih (b ++ [.inl d]) ha' hb' hna'
        rw [hstep, hrec]
        simp [List.append_assoc]
  have hpop : rqStep M (.inl src :: (l₂ ++ .inr (.ctrl incC) :: l₁), [], out) =
      (l₂ ++ .inr (.ctrl nextC) :: (l₁ ++ [.inl dst]), [], out) := by
    have hmk : rqMark (l₂ ++ .inr (.ctrl incC) :: l₁) = some (.ctrl incC) := by
      rw [rqMark_append, rqMark_of_noMk hl₂]; rfl
    have hrw : (l₂ ++ .inr (.ctrl incC) :: l₁).map (M.rewrite (.inl src)) =
        l₂ ++ .inr (.ctrl nextC) :: l₁ := by
      rw [List.map_append, rqRewrite_of_noMk M _ hl₂, List.map_cons, rqRewrite_of_noMk M _ hl₁]
      rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
    have hpd : M.pushData src (some (.ctrl incC)) = [.inl dst] := by
      rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
    unfold rqStep; dsimp only; rw [hrw, hmk, hpd]; simp [List.append_assoc]
  have hl1d : RQNoMk (l₁ ++ [.inl dst]) := fun u hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact hl₁ u hu
    · rw [List.mem_singleton.mp hu]; intro ph h; cases h
  have hpdNext : ∀ d : Fin 4, M.pushData d (some (.ctrl nextC)) = [.inl d] := fun d => by
    rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> fin_cases d <;> rfl
  have hrot2 := rqStep_rot_ctrl M nextC l₂ (l₁ ++ [.inl dst]) [] out hl₂ hl1d
    (fun d _ => by
      rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> fin_cases d <;> rfl)
    (fun d _ u hu => by rw [hpdNext, List.mem_singleton] at hu; subst hu; intro ph h; cases h)
  rw [rqFlatMap_id hpdNext hl₂] at hrot2
  have hneSD : src ≠ dst := by
    rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  refine ⟨l₁ ++ [.inl dst] ++ l₂, fun u hu => ?_, by simp, fun d hd1 hd2 => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (hu | rfl) | hu
    · exact hl₁ u hu
    · intro ph h; cases h
    · exact hl₂ u hu
  · simp [List.count_append, Ne.symm hd1, Ne.symm hd2]
  · simp [List.count_append, hneSD]; omega
  · simp [List.count_append, Ne.symm hneSD]; omega
  · have hlen : (l₁ ++ .inl src :: l₂).length = l₂.length + (1 + l₁.length) := by simp; omega
    rw [hlen, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    have h1 := hrot1 l₁ [] hl₁ (fun _ h => by cases h) hnot
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 hpop hrot2 ⊢
    rw [h1, hpop, hrot2]

private theorem grid_inner {K : ℕ} (hK : K < 20) (spec : Fin (K + 1) → ℕ × ℕ × ℕ) :
    ∀ (rem_b : ℕ) (xs : List (RQSym 4 K 6)) (out : List Bool), RQNoMk xs →
      xs.count (.inl 3) = rem_b → 0 < rem_b →
      ∃ xs' t, RQNoMk xs' ∧ xs'.length = xs.length ∧
        xs'.count (.inl 0) = xs.count (.inl 0) ∧ xs'.count (.inl 1) = xs.count (.inl 1) ∧
        xs'.count (.inl 2) = xs.count (.inl 2) + rem_b ∧ xs'.count (.inl 3) = 0 ∧
        t ≤ rem_b * (K + 4) * (xs.length + 1) ∧
        (rqStep (gridMachine hK spec))^[t] (xs ++ [.inr (.emit 0)], [], out) =
          (xs' ++ [.inr (.ctrl 4)], [],
            out ++ (List.range rem_b).flatMap fun j =>
              (List.finRange (K + 1)).flatMap fun k =>
                uNum ((spec k).1 * xs.count (.inl 0) +
                  (spec k).2.1 * (xs.count (.inl 2) + j) + (spec k).2.2))
  | 0, _, _, _, _, hpos => absurd hpos (Nat.lt_irrefl 0)
  | 1, xs, out, hxs, hbr, _ => by
    let M := gridMachine hK spec
    have hmem : (Sum.inl 3 : RQSym 4 K 6) ∈ xs := List.count_pos_iff.mp (by omega)
    have h1 := rqStep_emitAll M (fun d _ => by fin_cases d <;> rfl)
      (fun d _ => by fin_cases d <;> rfl) hxs [] out
    have hsum_eq : ∀ k : Fin (K + 1),
        (∑ d : Fin 4, M.coeff k d * xs.count (.inl d)) + M.const k =
          (spec k).1 * xs.count (.inl 0) + (spec k).2.1 * xs.count (.inl 2) + (spec k).2.2 :=
      fun k => by simp [M, gridMachine, Fin.sum_univ_four]
    simp_rw [hsum_eq] at h1
    let w0 := (List.finRange (K + 1)).flatMap fun k =>
      uNum ((spec k).1 * xs.count (.inl 0) + (spec k).2.1 * xs.count (.inl 2) + (spec k).2.2)
    obtain ⟨xs', hxs', hlen, hoth, hb, hbr', h2⟩ :=
      grid_rot_inc hK spec 3 2 2 3 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hxs hmem (out ++ w0)
    have hbr0 : xs'.count (.inl 3) = 0 := by omega
    have hnoBr : xs'.any (· == .inl 3) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨s, hs, hEq⟩
      have : s = .inl 3 := beq_iff_eq.mp hEq
      subst this; have := List.count_pos_iff.mpr hs; omega
    have h3 : rqStep M (.inr (.ctrl 3) :: xs', [], out ++ w0) =
        (xs' ++ [.inr (.ctrl 4)], [], out ++ w0) := by
      simp [M, rqStep, gridMachine, hnoBr]
    have h1' : (rqStep M)^[(K + 1) * (xs.length + 1)] (xs ++ [.inr (.emit 0)], [], out) =
        (xs ++ [.inr (.ctrl 2)], [], out ++ w0) := h1
    refine ⟨xs', 1 + xs.length + (K + 1) * (xs.length + 1), hxs', hlen,
      hoth 0 (by decide) (by decide), hoth 1 (by decide) (by decide), hb, hbr0, by nlinarith, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, h1', h2, h3]
    simp [w0]
  | rem_b + 2, xs, out, hxs, hbr, _ => by
    let M := gridMachine hK spec
    have hmem : (Sum.inl 3 : RQSym 4 K 6) ∈ xs := List.count_pos_iff.mp (by omega)
    have h1 := rqStep_emitAll M (fun d _ => by fin_cases d <;> rfl)
      (fun d _ => by fin_cases d <;> rfl) hxs [] out
    have hsum_eq : ∀ k : Fin (K + 1),
        (∑ d : Fin 4, M.coeff k d * xs.count (.inl d)) + M.const k =
          (spec k).1 * xs.count (.inl 0) + (spec k).2.1 * xs.count (.inl 2) + (spec k).2.2 :=
      fun k => by simp [M, gridMachine, Fin.sum_univ_four]
    simp_rw [hsum_eq] at h1
    let w0 := (List.finRange (K + 1)).flatMap fun k =>
      uNum ((spec k).1 * xs.count (.inl 0) + (spec k).2.1 * xs.count (.inl 2) + (spec k).2.2)
    have h1' : (rqStep M)^[(K + 1) * (xs.length + 1)] (xs ++ [.inr (.emit 0)], [], out) =
        (xs ++ [.inr (.ctrl 2)], [], out ++ w0) := h1
    obtain ⟨xs₁, hxs₁, hlen₁, hoth₁, hb₁, hbr₁, h2⟩ :=
      grid_rot_inc hK spec 3 2 2 3 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hxs hmem (out ++ w0)
    have hbr₁_eq : xs₁.count (.inl 3) = rem_b + 1 := by omega
    have hhasBr : xs₁.any (· == .inl 3) = true := by
      rw [List.any_eq_true]
      exact ⟨.inl 3, List.count_pos_iff.mp (by omega), by simp⟩
    have h3 : rqStep M (.inr (.ctrl 3) :: xs₁, [], out ++ w0) =
        (xs₁ ++ [.inr (.emit 0)], [], out ++ w0) := by
      simp [M, rqStep, gridMachine, hhasBr]
    obtain ⟨xs', t', hxs', hlen', ha', har', hb', hbr', ht', h4⟩ :=
      grid_inner hK spec (rem_b + 1) xs₁ (out ++ w0) hxs₁ hbr₁_eq (Nat.zero_lt_succ rem_b)
    have ha₁ := hoth₁ 0 (by decide) (by decide)
    have har₁ := hoth₁ 1 (by decide) (by decide)
    refine ⟨xs', t' + (1 + xs.length + (K + 1) * (xs.length + 1)), hxs', hlen'.trans hlen₁,
      ha'.trans ha₁, har'.trans har₁, by omega, hbr', ?_, ?_⟩
    · rw [hlen₁] at ht'; nlinarith
    · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one, h1', h2, h3, h4, List.append_assoc]
      congr 3
      conv_rhs => rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [w0, Nat.add_zero, ha₁, hb₁]
      congr 1
      refine List.flatMap_congr fun j _ => ?_
      refine List.flatMap_congr fun k _ => ?_
      congr 1; rw [Nat.succ_eq_add_one]; ring

private theorem grid_outer {K : ℕ} (hK : K < 20) (spec : Fin (K + 1) → ℕ × ℕ × ℕ) (B_steps : ℕ) :
    ∀ (rem_a : ℕ) (xs : List (RQSym 4 K 6)) (out : List Bool), RQNoMk xs →
      xs.count (.inl 1) = rem_a → xs.count (.inl 2) = 0 → xs.count (.inl 3) = B_steps →
      ∃ xs' t, RQNoMk xs' ∧ t ≤ (rem_a + 1) * (B_steps + 1) * (K + 8) * (xs.length + 1) ∧
        (rqStep (gridMachine hK spec))^[t] (.inr (.ctrl 0) :: xs, [], out) =
          (xs', [], out ++ gridOut spec (xs.count (.inl 0)) rem_a B_steps)
  | 0, xs, out, hxs, har0, _, _ => by
    let M := gridMachine hK spec
    have hnoA : xs.any (· == .inl 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨s, hs, hEq⟩
      have : s = .inl 1 := beq_iff_eq.mp hEq
      subst this; have := List.count_pos_iff.mpr hs; omega
    have h1 : rqStep M (.inr (.ctrl 0) :: xs, [], out) = (xs, [], out) := by
      simp [M, rqStep, gridMachine, hnoA]
    refine ⟨xs, 1, hxs,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega), ?_⟩
    simpa [gridOut] using h1
  | rem_a + 1, xs, out, hxs, har, hb0, hbr => by
    let M := gridMachine hK spec
    have hhasA : xs.any (· == .inl 1) = true := by
      rw [List.any_eq_true]
      exact ⟨.inl 1, List.count_pos_iff.mp (by omega), by simp⟩
    have hstep1 : rqStep M (.inr (.ctrl 0) :: xs, [], out) = (xs ++ [.inr (.ctrl 1)], [], out) := by
      simp [M, rqStep, gridMachine, hhasA]
    have hrotB : (rqStep M)^[xs.length] (xs ++ [.inr (.ctrl 1)], [], out) =
        (.inr (.ctrl 1) :: xs, [], out) := by
      have hpd1 : ∀ d : Fin 4, M.pushData d (some (.ctrl 1)) = [.inl d] := fun d => by
        fin_cases d <;> rfl
      have hr := rqStep_rot_ctrl M 1 xs [] [] out hxs (fun _ h => by cases h)
        (fun d _ => by fin_cases d <;> rfl)
        (fun d _ u hu => by rw [hpd1, List.mem_singleton] at hu; subst hu; intro ph h; cases h)
      rw [rqFlatMap_id hpd1 hxs] at hr
      simpa using hr
    cases B_steps with
    | zero =>
      have hnoB : xs.any (· == .inl 3) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨s, hs, hEq⟩
        have : s = .inl 3 := beq_iff_eq.mp hEq
        subst this; have := List.count_pos_iff.mpr hs; omega
      have hstep2 : rqStep M (.inr (.ctrl 1) :: xs, [], out) = (xs, [], out) := by
        simp [M, rqStep, gridMachine, hnoB]
      refine ⟨xs, 1 + xs.length + 1, hxs, ?_, ?_⟩
      · have : 2 ≤ (rem_a + 1 + 1) * (0 + 1) * (K + 8) := by
          have : 1 ≤ (rem_a + 1 + 1) * (0 + 1) := by omega
          nlinarith
        nlinarith
      · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
          hstep1, hrotB, hstep2]
        simp [gridOut]
    | succ B' =>
      have hhasB : xs.any (· == .inl 3) = true := by
        rw [List.any_eq_true]
        exact ⟨.inl 3, List.count_pos_iff.mp (by omega), by simp⟩
      have hstep2 : rqStep M (.inr (.ctrl 1) :: xs, [], out) =
          (xs ++ [.inr (.emit 0)], [], out) := by
        simp [M, rqStep, gridMachine, hhasB]
      obtain ⟨xs₁, t₁, hxs₁, hlen₁, ha₁, har₁, hb₁, hbr₁, ht₁, hinner⟩ :=
        grid_inner hK spec (B' + 1) xs out hxs hbr (Nat.zero_lt_succ B')
      let w0 := (List.range (B' + 1)).flatMap fun j =>
        (List.finRange (K + 1)).flatMap fun k =>
          uNum ((spec k).1 * xs.count (.inl 0) +
            (spec k).2.1 * (xs.count (.inl 2) + j) + (spec k).2.2)
      let resetF : RQSym 4 K 6 → List (RQSym 4 K 6) := fun s => match s with
        | .inl d => M.pushData d (some (.ctrl 4)) | .inr _ => []
      let xs₂ := xs₁.flatMap resetF
      have hresetRot : (rqStep M)^[xs₁.length] (xs₁ ++ [.inr (.ctrl 4)], [], out ++ w0) =
          (.inr (.ctrl 4) :: xs₂, [], out ++ w0) := by
        have hr := rqStep_rot_ctrl M 4 xs₁ [] [] (out ++ w0) hxs₁ (fun _ h => by cases h)
          (fun d _ => by fin_cases d <;> rfl)
          (fun d _ u hu => by
            have hrf : M.pushData d (some (.ctrl 4)) = [.inl (if d = 2 then 3 else d)] := by
              fin_cases d <;> rfl
            rw [hrf, List.mem_singleton] at hu; subst hu; intro ph h; cases h)
        rw [List.nil_append] at hr
        rw [hr]; congr 3; funext s; cases s <;> rfl
      have hxs₂_props : RQNoMk xs₂ ∧ xs₂.length = xs₁.length ∧
          xs₂.count (.inl 0) = xs₁.count (.inl 0) ∧ xs₂.count (.inl 1) = xs₁.count (.inl 1) ∧
          xs₂.count (.inl 2) = 0 ∧
          xs₂.count (.inl 3) = xs₁.count (.inl 2) + xs₁.count (.inl 3) := by
        have hrf : ∀ d : Fin 4, resetF (.inl d) = [.inl (if d = 2 then 3 else d)] := fun d => by
          fin_cases d <;> rfl
        have aux : ∀ l : List (RQSym 4 K 6), RQNoMk l →
            RQNoMk (l.flatMap resetF) ∧ (l.flatMap resetF).length = l.length ∧
            (l.flatMap resetF).count (.inl 0) = l.count (.inl 0) ∧
            (l.flatMap resetF).count (.inl 1) = l.count (.inl 1) ∧
            (l.flatMap resetF).count (.inl 2) = 0 ∧
            (l.flatMap resetF).count (.inl 3) = l.count (.inl 2) + l.count (.inl 3) := fun l => by
          induction l with
          | nil => intro _; simp [RQNoMk]
          | cons s l ih =>
            intro hl
            cases s with
            | inr ph => exact absurd rfl (hl _ List.mem_cons_self ph)
            | inl d =>
              obtain ⟨hnm, hln, hc0, hc1, hc2, hc3⟩ :=
                ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
              rw [List.flatMap_cons, hrf d, List.singleton_append]
              refine ⟨fun u hu => ?_, by simp [hln], ?_, ?_, ?_, ?_⟩
              · rcases List.mem_cons.mp hu with rfl | hu
                · intro ph h; cases h
                · exact hnm u hu
              · fin_cases d <;> simp [hc0]
              · fin_cases d <;> simp [hc1]
              · fin_cases d <;> simp [hc2]
              · fin_cases d <;> simp [hc3] <;> omega
        exact aux xs₁ hxs₁
      obtain ⟨hxs₂, hlen₂, hc0₂, hc1₂, hc2₂, hc3₂⟩ := hxs₂_props
      have hstep3 : rqStep M (.inr (.ctrl 4) :: xs₂, [], out ++ w0) =
          (xs₂ ++ [.inr (.ctrl 5)], [], out ++ w0) := by
        simp [M, rqStep, gridMachine]
      have har₂ : (Sum.inl 1 : RQSym 4 K 6) ∈ xs₂ := List.count_pos_iff.mp (by omega)
      obtain ⟨xs₃, hxs₃, hlen₃, hoth₃, ha₃, har₃, hincA⟩ :=
        grid_rot_inc hK spec 1 0 5 0 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hxs₂ har₂ (out ++ w0)
      have hb₃ : xs₃.count (.inl 2) = 0 := (hoth₃ 2 (by decide) (by decide)).trans hc2₂
      have hbr₃ : xs₃.count (.inl 3) = B' + 1 := by
        rw [hoth₃ 3 (by decide) (by decide)]; omega
      obtain ⟨xs', t', hxs', ht', hrec⟩ := grid_outer hK spec (B' + 1) rem_a xs₃ (out ++ w0)
        hxs₃ (by omega) hb₃ hbr₃
      refine ⟨xs', t' + (xs₂.length + (1 + (xs₁.length + (t₁ + (1 + (xs.length + 1)))))),
        hxs', ?_, ?_⟩
      · rw [hlen₃, hlen₂, hlen₁] at ht'
        rw [hlen₂, hlen₁]
        have hstep_b : xs.length + (1 + (xs.length + (t₁ + (1 + (xs.length + 1))))) ≤
            (B' + 2) * (K + 8) * (xs.length + 1) := by
          have hex : (B' + 1) * (K + 4) * (xs.length + 1) + 3 * (xs.length + 1) ≤
              (B' + 2) * (K + 8) * (xs.length + 1) := by
            have hcoeff : (B' + 1) * (K + 4) + 3 ≤ (B' + 2) * (K + 8) := by
              have : (B' + 2) * (K + 8) = (B' + 1) * (K + 4) + 4 * (B' + 1) + (K + 8) := by ring
              omega
            have := Nat.mul_le_mul_right (xs.length + 1) hcoeff
            have hdist : ((B' + 1) * (K + 4) + 3) * (xs.length + 1) =
                (B' + 1) * (K + 4) * (xs.length + 1) + 3 * (xs.length + 1) := by ring
            omega
          omega
        have htot : (rem_a + 1) * (B' + 1 + 1) * (K + 8) * (xs.length + 1) +
            (B' + 2) * (K + 8) * (xs.length + 1) =
            (rem_a + 1 + 1) * (B' + 1 + 1) * (K + 8) * (xs.length + 1) := by ring
        omega
      · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_one,
          hstep1, hrotB, hstep2, hinner, hresetRot, hstep3, hincA, hrec,
          List.append_assoc]
        congr 3
        unfold gridOut
        conv_rhs => rw [List.range_succ_eq_map (n := rem_a), List.flatMap_cons, List.flatMap_map]
        simp only [w0, hb0, Nat.zero_add, Nat.add_zero, ha₃, hc0₂, ha₁]
        congr 1
        refine List.flatMap_congr fun i _ => ?_
        refine List.flatMap_congr fun j _ => ?_
        refine List.flatMap_congr fun k _ => ?_
        congr 1; rw [Nat.succ_eq_add_one]; ring

private def gridBlocks : Fin 3 → List (Fin 4)
  | 0 => [0]
  | 1 => [1]
  | 2 => [3]

def gridEmit {K : ℕ} (hK : K < 20) (spec : Fin (K + 1) → ℕ × ℕ × ℕ) : List Bool → List Bool :=
  rqRun (gridMachine hK spec) (rqInit (gridMachine hK spec) (by omega) gridBlocks 0)

theorem isPolyTime_gridEmit {K : ℕ} (hK : K < 20) (spec : Fin (K + 1) → ℕ × ℕ × ℕ) :
    IsPolyTime (gridEmit hK spec) :=
  isPolyTime_rqRun _ (isPolyTime_rqInit _ (by omega) gridBlocks 0)

theorem gridEmit_eq {K : ℕ} (hK : K < 12) (spec : Fin (K + 1) → ℕ × ℕ × ℕ)
    (A_init A_steps B_steps : ℕ) :
    gridEmit (by omega) spec (List.replicate A_init true ++ false ::
        (List.replicate A_steps true ++ false :: (List.replicate B_steps true ++ [false]))) =
      gridOut spec A_init A_steps B_steps := by
  have hK20 : K < 20 := by omega
  let M := gridMachine hK20 spec
  have hrep : ∀ (c : ℕ) (d : Fin 4),
      ((List.replicate c ()).flatMap fun _ => ([Sum.inl d] : List (RQSym 4 K 6))) =
        List.replicate c (.inl d) := fun c d => by
    induction c with | zero => rfl | succ c ih => simp [List.replicate_succ, ih]
  let xs : List (RQSym 4 K 6) :=
    List.replicate A_init (.inl 0) ++ List.replicate A_steps (.inl 1) ++
      List.replicate B_steps (.inl 3)
  have hxs : RQNoMk xs := fun u hu => by
    simp only [xs, List.mem_append, List.mem_replicate] at hu
    rcases hu with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> (intro ph h; cases h)
  have hca : xs.count (.inl 0) = A_init := by simp [xs, List.count_append, List.count_replicate]
  have hcar : xs.count (.inl 1) = A_steps := by simp [xs, List.count_append, List.count_replicate]
  have hcb : xs.count (.inl 2) = 0 := by simp [xs, List.count_append, List.count_replicate]
  have hcbr : xs.count (.inl 3) = B_steps := by simp [xs, List.count_append, List.count_replicate]
  obtain ⟨xs', t, hxs', ht, hrun⟩ := grid_outer hK20 spec B_steps A_steps xs [] hxs hcar hcb hcbr
  rw [hca, List.nil_append] at hrun
  have hinit : rqInit M (by omega) gridBlocks 0
      (List.replicate A_init true ++ false ::
        (List.replicate A_steps true ++ false :: (List.replicate B_steps true ++ [false]))) =
      rqFlat M (.inr (.ctrl 0) :: xs, [], []) := by
    have h := rqInit_eq3 M gridBlocks 0 A_init A_steps B_steps []
    simpa [gridBlocks, hrep, xs] using h
  have hlen : (rqFlat M (.inr (.ctrl 0) :: xs, [], [])).length = 5 * (xs.length + 1) + 6 := by
    rw [rqFlat_length]; simp
  have hA : A_steps ≤ xs.length := by simp [xs]; omega
  have hB : B_steps ≤ xs.length := by simp [xs]; omega
  have htb : t ≤ 3 * (rqFlat M (.inr (.ctrl 0) :: xs, [], [])).length ^ 4 + 1 := by
    set L := (rqFlat M (.inr (.ctrl 0) :: xs, [], [])).length
    have hL : xs.length + 1 ≤ L := by omega
    have h1 : (A_steps + 1) * (B_steps + 1) ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (A_steps + 1) * (B_steps + 1) * (K + 8) * (xs.length + 1) ≤ 20 * L ^ 3 := by
      have h3 := Nat.mul_le_mul h1 (show K + 8 ≤ 20 by omega)
      have h4 := Nat.mul_le_mul h3 hL
      nlinarith
    have hL6 : 6 ≤ L := by omega
    have h5 : 20 * L ^ 3 ≤ 3 * L ^ 4 + 1 := by nlinarith
    omega
  exact rqRun_eq M _ _ (.inr (.ctrl 0) :: xs, [], []) hinit
    (fun d => by fin_cases d <;> rfl) t xs' [] (gridOut spec A_init A_steps B_steps) hxs' hrun htb

def mulUnary : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), if b then [] else [true])) (fun _ => []) () ∘
    gridEmit (K := 0) (by omega) (fun _ => (0, 0, 1)) ∘
    prependConst [false]

theorem isPolyTime_mulUnary : IsPolyTime mulUnary :=
  ((isPolyTime_prependConst [false]).comp (isPolyTime_gridEmit (K := 0) (by omega) _)).comp
    (polyScan _ _ _)

theorem mulUnary_eq (a b : ℕ) :
    mulUnary (List.replicate a true ++ false :: (List.replicate b true ++ [false])) =
      List.replicate (a * b) true := by
  have hkeep : ∀ k, scan (fun (_ : Unit) c => ((), if c then [] else [true])) (fun _ => []) ()
      ((List.replicate k (uNum 1)).flatten) = List.replicate k true := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons]
      change true :: scan (fun (_ : Unit) c => ((), if c then [] else [true])) (fun _ => []) ()
        (List.replicate k (uNum 1)).flatten = true :: List.replicate k true
      rw [ih]
  unfold mulUnary
  simp only [Function.comp_apply, prependConst_eq, List.singleton_append]
  have hg := gridEmit_eq (K := 0) (by omega) (fun _ => (0, 0, 1)) 0 a b
  simp only [List.replicate_zero, List.nil_append] at hg
  rw [hg]
  have hout : gridOut (K := 0) (fun _ => (0, 0, 1)) 0 a b =
      (List.replicate (a * b) (uNum 1)).flatten := by
    have hfin : List.finRange 1 = [0] := rfl
    unfold gridOut
    simp only [hfin, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_mul,
      Nat.zero_add]
    have hinner : ∀ k, (List.range k).flatMap (fun _ => uNum 1) =
        (List.replicate k (uNum 1)).flatten := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; simp
    have houter : ∀ a b,
        (List.range a).flatMap (fun _ => (List.range b).flatMap (fun _ => uNum 1)) =
        (List.replicate (a * b) (uNum 1)).flatten := fun a b => by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, hinner b,
          ← List.flatten_append, ← List.replicate_add, Nat.succ_mul]
    exact houter a b
  rw [hout, hkeep]

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal
