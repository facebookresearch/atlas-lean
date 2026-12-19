/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeDefs

import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal.ReductionGraph
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.Host
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to SIMPLE MAX CUT on graphs of maximum degree 3

This module proves `satDec_polyManyOneRed_simpleMaxCutDegreeThree` in
`MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree`: SAT has a polynomial-time many-one
reduction to SIMPLE MAX CUT on graphs of maximum degree 3.

The construction is derived here. It composes the library's SAT to 3-COLOR reduction
`Cslib.Complexity.Karp.reduceCol` with a polynomial-time machine emitting the degree-at-most-3
SIMPLE MAX CUT instance built in
`CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal.ReductionGraph`:

* A global reference chain `Z(0), ..., Z(n + 3 m)` joined by `n + 3 m` paths of length 2 forces
  all `Z(s)` to share one side of any cut achieving the threshold.
* For each vertex `v < n` and color `k ∈ {0, 1, 2}`, a chain `X(v, k, 0), ..., X(v, k, m)` joined
  by `m` paths of length 2 forces all `X(v, k, s)` to share one side; vertex `v` receives color `k`
  when that side matches `Z(0)`.
* For each vertex `v < n`, a two-triangle gadget (12 edges, maximum cut 10) attached to `Z(v)` and
  `X(v, 0, 0), X(v, 1, 0), X(v, 2, 0)` achieves cut 10 iff at least one `X(v, k, 0)` matches `Z(v)`.
* For each edge `es[t] = (u, v)` (`t < m`) and color `k ∈ {0, 1, 2}`, a triangle gadget (6 edges,
  maximum cut 5) attached to `Z(n + 3 t + k)`, `X(u, k, t + 1)`, and `X(v, k, t + 1)` achieves cut
  5 iff `X(u, k, t + 1)` and `X(v, k, t + 1)` do not both match `Z(n + 3 t + k)`.

Every vertex has degree at most 3, and the threshold `K = 12 n + 21 m + 6 n m` equals `|E(G)|`
minus the number `2 n + 3 m` of edge-disjoint triangles, so a cut of size at least `K` exists iff
every non-triangle edge is cut and every triangle cuts 2 edges, which holds iff `H` is 3-colorable.

For the underlying NP-hardness result in the literature:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, comment (not read; unverified);
M. Yannakakis, *Node- and edge-deletion NP-complete problems*, Proc. 10th Annual ACM Symposium on
Theory of Computing (1978), 253-264, doi:10.1145/800133.804355 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree

section Helpers

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal

/-! ### Polynomial-time bit-string primitives -/

section PolyTime

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Program Turing Function
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private theorem polyReverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  let prog : Bool → TM2.Stmt (fun _ : Fin 2 => Bool) Bool Bool
    | false => moveB 0 1 some id false true
    | true => .halt
  let comp : Host.Comp := {
    K := Fin 2, Γ := fun _ => Bool, L := Bool, prog := prog,
    ks := [0, 1], ks_nodup := by decide, mem_ks := by decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 1) (gX := id)
    (start := false) (done := true) (Equiv.refl Bool) List.reverse (Polynomial.X + 1) rfl
  intro x
  obtain ⟨v, S, hr, _, ho, _⟩ := moveB_run (M := prog) (self := false) (next := true)
    (a := (0 : Fin 2)) (b := 1) (d := some) (g := id) rfl (by decide) x x [] false
    (update (fun _ : Fin 2 => ([] : List Bool)) 0 (x.map id)) (by simp) (by simp [IsBitBlock]) rfl
  refine ⟨v, S, hr.le (by simp), ?_⟩
  simpa [comp] using ho

private theorem scan_length_le {Q : Type} (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (φ : Q → ℕ)
    (hstep : ∀ q b, (step q b).2.length + φ (step q b).1 ≤ φ q + 1)
    (hfin : ∀ q, (finish q).length ≤ φ q) (q : Q) (l : List Bool) :
    (scan step finish q l).length ≤ l.length + φ q := by
  induction l generalizing q with
  | nil => simpa [scan] using hfin q
  | cons b l ih =>
    have h1 := ih (step q b).1
    have h2 := hstep q b
    simp only [scan, List.length_append, List.length_cons]
    omega

/-! ### 7-bit program counter and back-to-front rotation -/

private def enc7 (q : Fin 128) : List Bool :=
  [ q.1 % 2 == 1, (q.1 / 2) % 2 == 1, (q.1 / 4) % 2 == 1, (q.1 / 8) % 2 == 1,
    (q.1 / 16) % 2 == 1, (q.1 / 32) % 2 == 1, (q.1 / 64) % 2 == 1 ]

private theorem enc7_length (q : Fin 128) : (enc7 q).length = 7 := rfl

private def addBit7 (i : Fin 7) (acc : Fin 128) (b : Bool) : Fin 128 :=
  ⟨(acc.1 + if b then 2 ^ i.1 else 0) % 128, Nat.mod_lt _ (by decide)⟩

private theorem addBit7_val {i : Fin 7} {acc : Fin 128} {b : Bool}
    (h : acc.1 + (if b then 2 ^ i.1 else 0) < 128) :
    (addBit7 i acc b).1 = acc.1 + (if b then 2 ^ i.1 else 0) :=
  Nat.mod_eq_of_lt h

private theorem addBit7_bit {i : Fin 7} {acc : Fin 128} {x : ℕ}
    (h : acc.1 + (x % 2) * 2 ^ i.1 < 128) :
    (addBit7 i acc (x % 2 == 1)).1 = acc.1 + (x % 2) * 2 ^ i.1 := by
  have hb : (if (x % 2 == 1) = true then 2 ^ i.1 else 0) = (x % 2) * 2 ^ i.1 := by
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx]
  rw [addBit7_val (by rw [hb]; exact h), hb]

private theorem addBit7_fwd_enc7 (q : Fin 128) :
    addBit7 ⟨6, by decide⟩ (addBit7 ⟨5, by decide⟩ (addBit7 ⟨4, by decide⟩
      (addBit7 ⟨3, by decide⟩ (addBit7 ⟨2, by decide⟩ (addBit7 ⟨1, by decide⟩
        (addBit7 ⟨0, by decide⟩ 0 (q.1 % 2 == 1))
        ((q.1 / 2) % 2 == 1)) ((q.1 / 4) % 2 == 1))
      ((q.1 / 8) % 2 == 1)) ((q.1 / 16) % 2 == 1)) ((q.1 / 32) % 2 == 1))
      ((q.1 / 64) % 2 == 1) = q := by
  ext
  have hlt := q.2
  set a0 := addBit7 ⟨0, by decide⟩ 0 (q.1 % 2 == 1)
  set a1 := addBit7 ⟨1, by decide⟩ a0 ((q.1 / 2) % 2 == 1)
  set a2 := addBit7 ⟨2, by decide⟩ a1 ((q.1 / 4) % 2 == 1)
  set a3 := addBit7 ⟨3, by decide⟩ a2 ((q.1 / 8) % 2 == 1)
  set a4 := addBit7 ⟨4, by decide⟩ a3 ((q.1 / 16) % 2 == 1)
  set a5 := addBit7 ⟨5, by decide⟩ a4 ((q.1 / 32) % 2 == 1)
  set a6 := addBit7 ⟨6, by decide⟩ a5 ((q.1 / 64) % 2 == 1)
  have h0 : a0.1 = q.1 % 2 := by rw [addBit7_bit (by simp; omega)]; simp
  have h1 : a1.1 = a0.1 + ((q.1 / 2) % 2) * 2 := by
    rw [addBit7_bit (by rw [h0]; simp; omega)]; simp
  have h2 : a2.1 = a1.1 + ((q.1 / 4) % 2) * 4 := by
    rw [addBit7_bit (by rw [h1, h0]; simp; omega)]; simp
  have h3 : a3.1 = a2.1 + ((q.1 / 8) % 2) * 8 := by
    rw [addBit7_bit (by rw [h2, h1, h0]; simp; omega)]; simp
  have h4 : a4.1 = a3.1 + ((q.1 / 16) % 2) * 16 := by
    rw [addBit7_bit (by rw [h3, h2, h1, h0]; simp; omega)]; simp
  have h5 : a5.1 = a4.1 + ((q.1 / 32) % 2) * 32 := by
    rw [addBit7_bit (by rw [h4, h3, h2, h1, h0]; simp; omega)]; simp
  have h6 : a6.1 = a5.1 + ((q.1 / 64) % 2) * 64 := by
    rw [addBit7_bit (by rw [h5, h4, h3, h2, h1, h0]; simp; omega)]; simp
  omega

private theorem addBit7_rev_enc7 (q : Fin 128) :
    addBit7 ⟨0, by decide⟩ (addBit7 ⟨1, by decide⟩ (addBit7 ⟨2, by decide⟩
      (addBit7 ⟨3, by decide⟩ (addBit7 ⟨4, by decide⟩ (addBit7 ⟨5, by decide⟩
        (addBit7 ⟨6, by decide⟩ 0 ((q.1 / 64) % 2 == 1))
        ((q.1 / 32) % 2 == 1)) ((q.1 / 16) % 2 == 1))
      ((q.1 / 8) % 2 == 1)) ((q.1 / 4) % 2 == 1)) ((q.1 / 2) % 2 == 1))
      (q.1 % 2 == 1) = q := by
  ext
  have hlt := q.2
  set a0 := addBit7 ⟨6, by decide⟩ 0 ((q.1 / 64) % 2 == 1)
  set a1 := addBit7 ⟨5, by decide⟩ a0 ((q.1 / 32) % 2 == 1)
  set a2 := addBit7 ⟨4, by decide⟩ a1 ((q.1 / 16) % 2 == 1)
  set a3 := addBit7 ⟨3, by decide⟩ a2 ((q.1 / 8) % 2 == 1)
  set a4 := addBit7 ⟨2, by decide⟩ a3 ((q.1 / 4) % 2 == 1)
  set a5 := addBit7 ⟨1, by decide⟩ a4 ((q.1 / 2) % 2 == 1)
  set a6 := addBit7 ⟨0, by decide⟩ a5 (q.1 % 2 == 1)
  have h0 : a0.1 = ((q.1 / 64) % 2) * 64 := by rw [addBit7_bit (by simp; omega)]; simp
  have h1 : a1.1 = a0.1 + ((q.1 / 32) % 2) * 32 := by
    rw [addBit7_bit (by rw [h0]; simp; omega)]; simp
  have h2 : a2.1 = a1.1 + ((q.1 / 16) % 2) * 16 := by
    rw [addBit7_bit (by rw [h1, h0]; simp; omega)]; simp
  have h3 : a3.1 = a2.1 + ((q.1 / 8) % 2) * 8 := by
    rw [addBit7_bit (by rw [h2, h1, h0]; simp; omega)]; simp
  have h4 : a4.1 = a3.1 + ((q.1 / 4) % 2) * 4 := by
    rw [addBit7_bit (by rw [h3, h2, h1, h0]; simp; omega)]; simp
  have h5 : a5.1 = a4.1 + ((q.1 / 2) % 2) * 2 := by
    rw [addBit7_bit (by rw [h4, h3, h2, h1, h0]; simp; omega)]; simp
  have h6 : a6.1 = a5.1 + q.1 % 2 := by
    rw [addBit7_bit (by rw [h5, h4, h3, h2, h1, h0]; simp; omega)]; simp
  omega

private inductive RotQ
  | rd (i : Fin 7) (acc : Fin 128)
  | cp (q : Fin 128)
  deriving DecidableEq

private def rotQEquiv : RotQ ≃ (Fin 7 × Fin 128) ⊕ Fin 128 where
  toFun | .rd i a => .inl (i, a) | .cp q => .inr q
  invFun | .inl (i, a) => .rd i a | .inr q => .cp q
  left_inv | .rd _ _ => rfl | .cp _ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl

private instance instFintypeRotQ : Fintype RotQ := Fintype.ofEquiv _ rotQEquiv.symm

private def rotStep : RotQ → Bool → RotQ × List Bool
  | .rd i acc, b =>
    let acc' := addBit7 ⟨6 - i.1, by omega⟩ acc b
    if h : i.1 < 6 then (.rd ⟨i.1 + 1, by omega⟩ acc', [])
    else (.cp acc', [])
  | .cp q, b => (.cp q, [b])

private def rotFin : RotQ → List Bool
  | .rd _ _ => []
  | .cp q => (enc7 q).reverse

private def moveBackToFront7 (s : List Bool) : List Bool :=
  (scan rotStep rotFin (.rd 0 0) s.reverse).reverse

private theorem polyMoveBackToFront7 : IsPolyTime moveBackToFront7 :=
  (polyReverse.comp (polyScan rotStep rotFin (.rd 0 0))).comp polyReverse

private theorem length_moveBackToFront7_le (s : List Bool) :
    (moveBackToFront7 s).length ≤ s.length := by
  let φ : RotQ → ℕ
    | .rd i _ => i.1
    | .cp _ => 7
  have hlen : (scan rotStep rotFin (.rd 0 0) s.reverse).length ≤ s.reverse.length + 0 := by
    refine scan_length_le rotStep rotFin φ ?_ ?_ (.rd 0 0) s.reverse
    · intro q b
      cases q with
      | rd i acc =>
        simp only [rotStep]
        split_ifs with h
        · simp [φ]
        · simp [φ]; omega
      | cp q => simp [rotStep, φ]
    · intro q
      cases q with
      | rd i acc => simp [rotFin, φ]
      | cp q => simp [rotFin, enc7_length, φ]
  simpa [moveBackToFront7] using hlen

private theorem scan_rot_cp (q : Fin 128) (l : List Bool) :
    scan rotStep rotFin (.cp q) l = l ++ (enc7 q).reverse := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, rotStep, ih]

private theorem moveBackToFront7_eq (body : List Bool) (q : Fin 128) :
    moveBackToFront7 (body ++ enc7 q) = enc7 q ++ body := by
  unfold moveBackToFront7
  rw [List.reverse_append]
  change (scan rotStep rotFin (.rd 0 0)
    ((q.1 / 64 % 2 == 1) :: (q.1 / 32 % 2 == 1) :: (q.1 / 16 % 2 == 1) ::
     (q.1 / 8 % 2 == 1) :: (q.1 / 4 % 2 == 1) :: (q.1 / 2 % 2 == 1) ::
     (q.1 % 2 == 1) :: body.reverse)).reverse = enc7 q ++ body
  simp only [scan, rotStep, Fin.val_zero, Nat.sub_zero, show (0 : ℕ) < 6 by decide,
    show (1 : ℕ) < 6 by decide, show (2 : ℕ) < 6 by decide, show (3 : ℕ) < 6 by decide,
    show (4 : ℕ) < 6 by decide, show (5 : ℕ) < 6 by decide, show ¬ (6 : ℕ) < 6 by decide,
    ↓reduceDIte, List.nil_append]
  rw [addBit7_rev_enc7 q, scan_rot_cp, List.reverse_append, List.reverse_reverse,
    List.reverse_reverse]

/-! ### Generic 4-register unary stepper -/

private structure RegState where
  pc : Fin 128
  inp : List Bool
  reg : Fin 4 → ℕ × ℕ
  out : List Bool

private def encReg (p : ℕ × ℕ) : List Bool :=
  List.replicate p.1 true ++ false :: List.replicate p.2 true ++ [false]

private def encState (s : RegState) : List Bool :=
  enc7 s.pc ++ delimit s.inp ++ encReg (s.reg 0) ++ encReg (s.reg 1) ++
    encReg (s.reg 2) ++ encReg (s.reg 3) ++ s.out

private inductive Instr
  | halt
  | emit (w : List Bool) (q' : Fin 128)
  | drain (i : Fin 4) (wPos wZero : List Bool) (qPos qZero : Fin 128)
  | addReg (i : Fin 4) (k : ℕ) (q' : Fin 128)
  | clearReg (i : Fin 4) (q' : Fin 128)
  | readUnary (i : Fin 4) (qFalse qNil : Fin 128)

private def execInstr (P : Fin 128 → Instr) (s : RegState) : RegState :=
  match P s.pc with
  | .halt => s
  | .emit w q' => { s with pc := q', out := s.out ++ w }
  | .drain i wPos wZero qPos qZero =>
    match s.reg i with
    | (a + 1, b) =>
      { s with pc := qPos, reg := update s.reg i (a, b + 1), out := s.out ++ wPos }
    | (0, b) =>
      { s with pc := qZero, reg := update s.reg i (b, 0), out := s.out ++ wZero }
  | .addReg i k q' =>
    { s with pc := q', reg := update s.reg i ((s.reg i).1 + k, (s.reg i).2) }
  | .clearReg i q' =>
    { s with pc := q', reg := update s.reg i (0, 0) }
  | .readUnary i qFalse qNil =>
    match s.inp with
    | [] => { s with pc := qNil }
    | true :: rest =>
      { s with inp := rest, reg := update s.reg i ((s.reg i).1 + 1, (s.reg i).2) }
    | false :: rest => { s with pc := qFalse, inp := rest }

private inductive InpPhase | start | firstPay | copyMark | copyPay
  deriving DecidableEq

private def inpPhaseEquiv : InpPhase ≃ Fin 4 where
  toFun | .start => 0 | .firstPay => 1 | .copyMark => 2 | .copyPay => 3
  invFun | 0 => .start | 1 => .firstPay | 2 => .copyMark | 3 => .copyPay
  left_inv | .start => rfl | .firstPay => rfl | .copyMark => rfl | .copyPay => rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeInpPhase : Fintype InpPhase := Fintype.ofEquiv _ inpPhaseEquiv.symm

private inductive RegPhase
  | entry | copyA | copyB | drainPosA | drainZeroB | clearA | clearB
  deriving DecidableEq

private def regPhaseEquiv : RegPhase ≃ Fin 7 where
  toFun
    | .entry => 0 | .copyA => 1 | .copyB => 2 | .drainPosA => 3
    | .drainZeroB => 4 | .clearA => 5 | .clearB => 6
  invFun
    | 0 => .entry | 1 => .copyA | 2 => .copyB | 3 => .drainPosA
    | 4 => .drainZeroB | 5 => .clearA | 6 => .clearB
  left_inv
    | .entry => rfl | .copyA => rfl | .copyB => rfl | .drainPosA => rfl
    | .drainZeroB => rfl | .clearA => rfl | .clearB => rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeRegPhase : Fintype RegPhase := Fintype.ofEquiv _ regPhaseEquiv.symm

private inductive SQ
  | rd (i : Fin 7) (acc : Fin 128)
  | inp (pc : Fin 128) (ip : InpPhase) (br : Fin 3)
  | reg (pc : Fin 128) (j : Fin 4) (rp : RegPhase) (br : Fin 3)
  | out (pc : Fin 128) (br : Fin 3)

private def sqEquiv : SQ ≃
    (Fin 7 × Fin 128) ⊕ (Fin 128 × InpPhase × Fin 3) ⊕
    (Fin 128 × Fin 4 × RegPhase × Fin 3) ⊕ (Fin 128 × Fin 3) where
  toFun
    | .rd i a => .inl (i, a)
    | .inp p ip br => .inr (.inl (p, ip, br))
    | .reg p j rp br => .inr (.inr (.inl (p, j, rp, br)))
    | .out p br => .inr (.inr (.inr (p, br)))
  invFun
    | .inl (i, a) => .rd i a
    | .inr (.inl (p, ip, br)) => .inp p ip br
    | .inr (.inr (.inl (p, j, rp, br))) => .reg p j rp br
    | .inr (.inr (.inr (p, br))) => .out p br
  left_inv | .rd _ _ => rfl | .inp _ _ _ => rfl | .reg _ _ _ _ => rfl | .out _ _ => rfl
  right_inv
    | .inl _ => rfl | .inr (.inl _) => rfl
    | .inr (.inr (.inl _)) => rfl | .inr (.inr (.inr _)) => rfl

private instance instFintypeSQ : Fintype SQ := Fintype.ofEquiv _ sqEquiv.symm

private def nextReg (pc : Fin 128) (j : Fin 4) (br : Fin 3) : SQ :=
  if h : j.1 < 3 then .reg pc ⟨j.1 + 1, by omega⟩ .entry br else .out pc br

private def fwdStep (P : Fin 128 → Instr) : SQ → Bool → SQ × List Bool
  | .rd i acc, b =>
    let acc' := addBit7 i acc b
    if h : i.1 < 6 then (.rd ⟨i.1 + 1, by omega⟩ acc', [])
    else (.inp acc' .start 0, [])
  | .inp pc .start br, b =>
    match P pc with
    | .readUnary _ _ _ =>
      if b then (.inp pc .firstPay br, [])
      else (.reg pc 0 .entry 2, [false])
    | _ =>
      if b then (.inp pc .copyPay br, [true])
      else (.reg pc 0 .entry br, [false])
  | .inp pc .firstPay _, b =>
    (.inp pc .copyMark (if b then 1 else 0), [])
  | .inp pc .copyMark br, b =>
    if b then (.inp pc .copyPay br, [true])
    else (.reg pc 0 .entry br, [false])
  | .inp pc .copyPay br, b =>
    (.inp pc .copyMark br, [b])
  | .reg pc j .entry br, b =>
    match P pc with
    | .drain i _ _ _ _ =>
      if j = i then
        if b then (.reg pc j .drainPosA 1, [])
        else (.reg pc j .drainZeroB 0, [])
      else
        if b then (.reg pc j .copyA br, [true]) else (.reg pc j .copyB br, [false])
    | .addReg i k _ =>
      if j = i then
        let pre := List.replicate k true
        if b then (.reg pc j .copyA br, pre ++ [true]) else (.reg pc j .copyB br, pre ++ [false])
      else
        if b then (.reg pc j .copyA br, [true]) else (.reg pc j .copyB br, [false])
    | .clearReg i _ =>
      if j = i then
        if b then (.reg pc j .clearA br, []) else (.reg pc j .clearB br, [false])
      else
        if b then (.reg pc j .copyA br, [true]) else (.reg pc j .copyB br, [false])
    | .readUnary i _ _ =>
      if j = i ∧ br = 1 then
        if b then (.reg pc j .copyA br, [true, true]) else (.reg pc j .copyB br, [true, false])
      else
        if b then (.reg pc j .copyA br, [true]) else (.reg pc j .copyB br, [false])
    | _ =>
      if b then (.reg pc j .copyA br, [true]) else (.reg pc j .copyB br, [false])
  | .reg pc j .copyA br, b =>
    if b then (.reg pc j .copyA br, [true]) else (.reg pc j .copyB br, [false])
  | .reg pc j .copyB br, b =>
    if b then (.reg pc j .copyB br, [true]) else (nextReg pc j br, [false])
  | .reg pc j .drainPosA br, b =>
    if b then (.reg pc j .drainPosA br, [true]) else (.reg pc j .copyB br, [false, true])
  | .reg pc j .drainZeroB br, b =>
    if b then (.reg pc j .drainZeroB br, [true]) else (nextReg pc j br, [false, false])
  | .reg pc j .clearA br, b =>
    if b then (.reg pc j .clearA br, []) else (.reg pc j .clearB br, [false])
  | .reg pc j .clearB br, b =>
    if b then (.reg pc j .clearB br, []) else (nextReg pc j br, [false])
  | .out pc br, b => (.out pc br, [b])

private def fwdFin (P : Fin 128 → Instr) : SQ → List Bool
  | .out pc br =>
    match P pc with
    | .halt => enc7 pc
    | .emit w q' => w ++ enc7 q'
    | .drain _ wPos wZero qPos qZero =>
      if br = 1 then wPos ++ enc7 qPos else wZero ++ enc7 qZero
    | .addReg _ _ q' => enc7 q'
    | .clearReg _ q' => enc7 q'
    | .readUnary _ qFalse qNil =>
      if br = 2 then enc7 qNil else if br = 1 then enc7 pc else enc7 qFalse
  | _ => []

private def regStepRaw (P : Fin 128 → Instr) (s : List Bool) : List Bool :=
  moveBackToFront7 (scan (fwdStep P) (fwdFin P) (.rd 0 0) s)

private theorem polyRegStepRaw (P : Fin 128 → Instr) : IsPolyTime (regStepRaw P) :=
  (polyScan (fwdStep P) (fwdFin P) (.rd 0 0)).comp polyMoveBackToFront7

private def instrBound : Instr → ℕ
  | .halt => 0
  | .emit w _ => w.length
  | .drain _ wPos wZero _ _ => max wPos.length wZero.length
  | .addReg _ k _ => k
  | .clearReg _ _ => 0
  | .readUnary _ _ _ => 1

private def progBound (P : Fin 128 → Instr) : ℕ :=
  Finset.univ.sup fun q : Fin 128 => instrBound (P q)

private theorem instrBound_le_progBound (P : Fin 128 → Instr) (q : Fin 128) :
    instrBound (P q) ≤ progBound P :=
  Finset.le_sup (f := fun x : Fin 128 => instrBound (P x)) (Finset.mem_univ q)

private def instrTarget : Instr → ℕ
  | .drain i _ _ _ _ => i.1
  | .addReg i _ _ => i.1
  | .clearReg i _ => i.1
  | .readUnary i _ _ => i.1
  | _ => 4

private theorem length_regStepRaw_le (P : Fin 128 → Instr) (s : List Bool) :
    (regStepRaw P s).length ≤ s.length + (2 * progBound P + 10) := by
  let B := progBound P
  let φ : SQ → ℕ
    | .rd _ _ => 2 * B + 10
    | .inp _ _ _ => 2 * B + 10
    | .reg pc j rp _ =>
      let rem := if j.1 < instrTarget (P pc) ∨ (j.1 = instrTarget (P pc) ∧ rp = .entry)
        then B else 0
      let ex := if rp = .drainPosA ∨ rp = .drainZeroB then 1 else 0
      rem + ex + B + 8
    | .out _ _ => B + 8
  have hlen : (scan (fwdStep P) (fwdFin P) (.rd 0 0) s).length ≤ s.length + (2 * B + 10) := by
    refine scan_length_le (fwdStep P) (fwdFin P) φ ?_ ?_ (.rd 0 0) s
    · intro q b
      cases q with
      | rd i acc =>
        simp only [fwdStep]
        split_ifs <;> simp [φ]
      | inp pc ip br =>
        cases ip <;> simp only [fwdStep]
        · cases hP : P pc <;> cases b <;> simp only [φ, List.length_nil, List.length_singleton,
            reduceCtorEq, or_self, ↓reduceIte, and_true] <;> (try split_ifs) <;> omega
        · cases b <;> simp [φ]
        · cases b <;> simp only [φ, List.length_singleton, reduceCtorEq, or_self, ↓reduceIte,
            and_true] <;> (try split_ifs) <;> omega
        · simp [φ]; omega
      | reg pc j rp br =>
        have hB : instrBound (P pc) ≤ B := instrBound_le_progBound P pc
        cases rp with
        | entry =>
          cases hP : P pc with
          | drain i wPos wZero qPos qZero =>
            simp only [fwdStep, hP]
            by_cases hji : j = i
            · subst hji; cases b <;> simp [φ, hP, instrTarget] <;> omega
            · cases b <;> simp only [hji, ↓reduceIte, List.length_singleton, φ, hP, instrTarget,
                reduceCtorEq, and_false, or_false] <;>
                (have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); split_ifs <;> omega)
          | addReg i k q' =>
            simp only [instrBound, hP] at hB
            simp only [fwdStep, hP]
            by_cases hji : j = i
            · subst hji; cases b <;> simp [φ, hP, instrTarget] <;> omega
            · cases b <;> simp only [hji, ↓reduceIte, List.length_singleton, φ, hP, instrTarget,
                reduceCtorEq, and_false, or_false] <;>
                (have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); split_ifs <;> omega)
          | clearReg i q' =>
            simp only [fwdStep, hP]
            by_cases hji : j = i
            · subst hji; cases b <;> simp [φ, hP, instrTarget] <;> omega
            · cases b <;> simp only [hji, ↓reduceIte, List.length_singleton, φ, hP, instrTarget,
                reduceCtorEq, and_false, or_false] <;>
                (have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); split_ifs <;> omega)
          | readUnary i qFalse qNil =>
            simp only [instrBound, hP] at hB
            simp only [fwdStep, hP]
            by_cases hji : j = i
            · subst hji
              by_cases hbr : br = 1 <;> cases b <;> simp [φ, hP, instrTarget, hbr] <;> omega
            · cases b <;> simp only [hji, false_and, ↓reduceIte, List.length_singleton, φ, hP,
                instrTarget, reduceCtorEq, and_false, or_false] <;>
                (have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); split_ifs <;> omega)
          | halt | emit _ _ =>
            cases b <;> simp [fwdStep, hP, φ, instrTarget] <;> omega
        | copyA | clearA =>
          cases b <;> simp [fwdStep, φ] <;> omega
        | copyB | clearB =>
          cases b
          · simp only [fwdStep, nextReg, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hj
            · simp only [φ, List.length_singleton, reduceCtorEq, or_self, ↓reduceIte, and_true,
                and_false, or_false]
              by_cases hlt : j.1 < instrTarget (P pc)
              · have h1 : j.1 + 1 < instrTarget (P pc) ∨ j.1 + 1 = instrTarget (P pc) := by
                  by_cases he : j.1 + 1 = instrTarget (P pc)
                  · exact Or.inr he
                  · exact Or.inl (by omega)
                simp only [hlt, h1, ↓reduceIte]; omega
              · have h1 : ¬ (j.1 + 1 < instrTarget (P pc) ∨ j.1 + 1 = instrTarget (P pc)) := by
                  rintro (h | h) <;> omega
                simp only [hlt, h1, ↓reduceIte]; omega
            · simp [φ]; omega
          · simp [fwdStep, φ, Nat.add_comm]
        | drainPosA =>
          cases b <;> simp [fwdStep, φ] <;> omega
        | drainZeroB =>
          cases b
          · simp only [fwdStep, nextReg, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hj
            · simp only [φ, List.length_cons, List.length_nil, reduceCtorEq, or_self, or_true,
                ↓reduceIte, and_true, and_false, or_false]
              by_cases hlt : j.1 < instrTarget (P pc)
              · have h1 : j.1 + 1 < instrTarget (P pc) ∨ j.1 + 1 = instrTarget (P pc) := by
                  by_cases he : j.1 + 1 = instrTarget (P pc)
                  · exact Or.inr he
                  · exact Or.inl (by omega)
                simp only [hlt, h1, ↓reduceIte]; omega
              · have h1 : ¬ (j.1 + 1 < instrTarget (P pc) ∨ j.1 + 1 = instrTarget (P pc)) := by
                  rintro (h | h) <;> omega
                simp only [hlt, h1, ↓reduceIte]; omega
            · simp [φ]; omega
          · simp [fwdStep, φ]; omega
      | out pc br => simp [fwdStep, φ]; omega
    · intro q
      cases q with
      | out pc br =>
        have hB : instrBound (P pc) ≤ B := instrBound_le_progBound P pc
        cases hP : P pc <;> simp only [fwdFin, hP, enc7_length, φ, instrBound] at hB ⊢
        · omega
        · simp [enc7_length]; omega
        · split_ifs <;> simp [enc7_length] <;> omega
        · omega
        · omega
        · split_ifs <;> simp [enc7_length]
      | _ => simp [fwdFin]
  exact (length_moveBackToFront7_le _).trans hlen

/-! ### Correctness of `regStepRaw` on encoded states -/

private theorem scan_fwd_out (P : Fin 128 → Instr) (pc : Fin 128) (br : Fin 3) (o : List Bool) :
    scan (fwdStep P) (fwdFin P) (.out pc br) o = o ++ fwdFin P (.out pc br) := by
  induction o with
  | nil => rfl
  | cons b o ih => simp [scan, fwdStep, ih]

private theorem scan_fwd_copyB (P : Fin 128 → Instr) (pc : Fin 128) (j : Fin 4) (br : Fin 3)
    (b : ℕ) (rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.reg pc j .copyB br) (List.replicate b true ++ false :: rest) =
      List.replicate b true ++ false :: scan (fwdStep P) (fwdFin P) (nextReg pc j br) rest := by
  induction b with
  | zero => rfl
  | succ b ih => simp [List.replicate_succ, scan, fwdStep, ih]

private theorem scan_fwd_copyA (P : Fin 128 → Instr) (pc : Fin 128) (j : Fin 4) (br : Fin 3)
    (a b : ℕ) (rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.reg pc j .copyA br) (encReg (a, b) ++ rest) =
      encReg (a, b) ++ scan (fwdStep P) (fwdFin P) (nextReg pc j br) rest := by
  induction a with
  | zero =>
    simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan, fwdStep,
      Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [scan_fwd_copyB]
  | succ a ih =>
    simp only [encReg, List.replicate_succ, List.cons_append, scan, fwdStep, ↓reduceIte,
      List.append_assoc] at ih ⊢
    exact congrArg (true :: ·) ih

private theorem scan_fwd_drainPosA (P : Fin 128 → Instr) (pc : Fin 128) (j : Fin 4) (br : Fin 3)
    (a b : ℕ) (rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.reg pc j .drainPosA br) (encReg (a, b) ++ rest) =
      encReg (a, b + 1) ++ scan (fwdStep P) (fwdFin P) (nextReg pc j br) rest := by
  induction a with
  | zero =>
    simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan, fwdStep,
      Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.append_assoc]
    rw [scan_fwd_copyB]
  | succ a ih =>
    simp only [encReg, List.replicate_succ, List.cons_append, scan, fwdStep, ↓reduceIte,
      List.append_assoc] at ih ⊢
    exact congrArg (true :: ·) ih

private theorem scan_fwd_drainZeroB (P : Fin 128 → Instr) (pc : Fin 128) (j : Fin 4) (br : Fin 3)
    (b : ℕ) (rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.reg pc j .drainZeroB br)
      (List.replicate b true ++ false :: rest) =
      encReg (b, 0) ++ scan (fwdStep P) (fwdFin P) (nextReg pc j br) rest := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp [List.replicate_succ, scan, fwdStep, ih, encReg]

private theorem scan_fwd_clearB (P : Fin 128 → Instr) (pc : Fin 128) (j : Fin 4) (br : Fin 3)
    (b : ℕ) (rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.reg pc j .clearB br) (List.replicate b true ++ false :: rest) =
      false :: scan (fwdStep P) (fwdFin P) (nextReg pc j br) rest := by
  induction b with
  | zero => rfl
  | succ b ih => simp [List.replicate_succ, scan, fwdStep, ih]

private theorem scan_fwd_clearA (P : Fin 128 → Instr) (pc : Fin 128) (j : Fin 4) (br : Fin 3)
    (a b : ℕ) (rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.reg pc j .clearA br) (encReg (a, b) ++ rest) =
      encReg (0, 0) ++ scan (fwdStep P) (fwdFin P) (nextReg pc j br) rest := by
  induction a with
  | zero =>
    simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan, fwdStep,
      Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [scan_fwd_clearB]
  | succ a ih =>
    simp only [encReg, List.replicate_succ, List.cons_append, scan, fwdStep, ↓reduceIte,
      List.nil_append] at ih ⊢
    exact ih

private theorem scan_fwd_reg_unchanged (P : Fin 128 → Instr) (pc : Fin 128) (j : Fin 4)
    (br : Fin 3) (p : ℕ × ℕ) (rest : List Bool)
    (h : match P pc with
      | .drain i _ _ _ _ | .addReg i _ _ | .clearReg i _ => j ≠ i
      | .readUnary i _ _ => ¬ (j = i ∧ br = 1)
      | _ => True) :
    scan (fwdStep P) (fwdFin P) (.reg pc j .entry br) (encReg p ++ rest) =
      encReg p ++ scan (fwdStep P) (fwdFin P) (nextReg pc j br) rest := by
  rcases p with ⟨a, b⟩
  cases a with
  | zero =>
    simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan,
      List.append_assoc]
    cases hP : P pc <;> simp only [hP] at h <;>
      simp only [fwdStep, hP, h, Bool.false_eq_true, ↓reduceIte, List.singleton_append,
        scan_fwd_copyB]
  | succ a =>
    simp only [encReg, List.replicate_succ, List.cons_append, scan, List.append_assoc]
    have hc := scan_fwd_copyA P pc j br a b rest
    simp only [encReg, List.append_assoc, List.cons_append] at hc
    cases hP : P pc <;> simp only [hP] at h <;>
      simp only [fwdStep, hP, h, ↓reduceIte, List.singleton_append, hc]

private theorem scan_fwd_inp_copy (P : Fin 128 → Instr) (pc : Fin 128) (br : Fin 3)
    (inp rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.inp pc .copyMark br) (delimit inp ++ rest) =
      delimit inp ++ scan (fwdStep P) (fwdFin P) (.reg pc 0 .entry br) rest := by
  induction inp with
  | nil => rfl
  | cons b inp ih => simp [delimit, scan, fwdStep, ih]

private theorem scan_fwd_rd (P : Fin 128 → Instr) (q : Fin 128) (rest : List Bool) :
    scan (fwdStep P) (fwdFin P) (.rd 0 0) (enc7 q ++ rest) =
      scan (fwdStep P) (fwdFin P) (.inp q .start 0) rest := by
  dsimp only [enc7]
  simp only [List.cons_append, List.nil_append, scan, fwdStep, Fin.val_zero,
    show (0 : ℕ) < 6 by decide, show (1 : ℕ) < 6 by decide, show (2 : ℕ) < 6 by decide,
    show (3 : ℕ) < 6 by decide, show (4 : ℕ) < 6 by decide, show (5 : ℕ) < 6 by decide,
    show ¬ (6 : ℕ) < 6 by decide, ↓reduceDIte, List.nil_append]
  change scan (fwdStep P) (fwdFin P) (.inp (addBit7 ⟨6, by decide⟩ (addBit7 ⟨5, by decide⟩
    (addBit7 ⟨4, by decide⟩ (addBit7 ⟨3, by decide⟩ (addBit7 ⟨2, by decide⟩
      (addBit7 ⟨1, by decide⟩ (addBit7 ⟨0, by decide⟩ 0 (q.1 % 2 == 1))
        ((q.1 / 2) % 2 == 1)) ((q.1 / 4) % 2 == 1)) ((q.1 / 8) % 2 == 1))
      ((q.1 / 16) % 2 == 1)) ((q.1 / 32) % 2 == 1)) ((q.1 / 64) % 2 == 1)) .start 0) rest = _
  rw [addBit7_fwd_enc7 q]

private theorem scan_fwd_regs_copy (P : Fin 128 → Instr) (pc : Fin 128) (br : Fin 3)
    (reg : Fin 4 → ℕ × ℕ) (o : List Bool)
    (h : ∀ j : Fin 4, match P pc with
      | .drain i _ _ _ _ | .addReg i _ _ | .clearReg i _ => j ≠ i
      | .readUnary i _ _ => ¬ (j = i ∧ br = 1)
      | _ => True) :
    scan (fwdStep P) (fwdFin P) (.reg pc 0 .entry br)
      (encReg (reg 0) ++ encReg (reg 1) ++ encReg (reg 2) ++ encReg (reg 3) ++ o) =
      encReg (reg 0) ++ encReg (reg 1) ++ encReg (reg 2) ++ encReg (reg 3) ++ o ++
        fwdFin P (.out pc br) := by
  simp only [List.append_assoc]
  rw [scan_fwd_reg_unchanged P pc 0 br (reg 0) _ (h 0)]
  change encReg (reg 0) ++ scan (fwdStep P) (fwdFin P) (.reg pc 1 .entry br) _ = _
  rw [scan_fwd_reg_unchanged P pc 1 br (reg 1) _ (h 1)]
  change encReg (reg 0) ++ (encReg (reg 1) ++
    scan (fwdStep P) (fwdFin P) (.reg pc 2 .entry br) _) = _
  rw [scan_fwd_reg_unchanged P pc 2 br (reg 2) _ (h 2)]
  change encReg (reg 0) ++ (encReg (reg 1) ++ (encReg (reg 2) ++
    scan (fwdStep P) (fwdFin P) (.reg pc 3 .entry br) _)) = _
  rw [scan_fwd_reg_unchanged P pc 3 br (reg 3) _ (h 3)]
  change encReg (reg 0) ++ (encReg (reg 1) ++ (encReg (reg 2) ++ (encReg (reg 3) ++
    scan (fwdStep P) (fwdFin P) (.out pc br) o))) = _
  rw [scan_fwd_out]

private theorem scan_fwd_reg_one (P : Fin 128 → Instr) (pc : Fin 128) (i : Fin 4)
    (br : Fin 3) (reg : Fin 4 → ℕ × ℕ) (p' : ℕ × ℕ) (br' : Fin 3) (o : List Bool)
    (hother : ∀ j : Fin 4, j ≠ i → match P pc with
      | .drain i' _ _ _ _ | .addReg i' _ _ | .clearReg i' _ => j ≠ i'
      | .readUnary i' _ _ => ¬ (j = i' ∧ br = 1)
      | _ => True)
    (hother' : ∀ j : Fin 4, j ≠ i → match P pc with
      | .drain i' _ _ _ _ | .addReg i' _ _ | .clearReg i' _ => j ≠ i'
      | .readUnary i' _ _ => ¬ (j = i' ∧ br' = 1)
      | _ => True)
    (hi : ∀ rest,
      scan (fwdStep P) (fwdFin P) (.reg pc i .entry br) (encReg (reg i) ++ rest) =
        encReg p' ++ scan (fwdStep P) (fwdFin P) (nextReg pc i br') rest) :
    scan (fwdStep P) (fwdFin P) (.reg pc 0 .entry br)
      (encReg (reg 0) ++ encReg (reg 1) ++ encReg (reg 2) ++ encReg (reg 3) ++ o) =
      encReg (update reg i p' 0) ++ encReg (update reg i p' 1) ++
        encReg (update reg i p' 2) ++ encReg (update reg i p' 3) ++ o ++
        fwdFin P (.out pc br') := by
  simp only [List.append_assoc]
  fin_cases i <;> dsimp only at hi hother hother' ⊢
  · change ∀ rest, scan (fwdStep P) (fwdFin P) (.reg pc 0 .entry br) (encReg (reg 0) ++ rest) =
      encReg p' ++ scan (fwdStep P) (fwdFin P) (nextReg pc 0 br') rest at hi
    rw [hi]
    change encReg p' ++ scan (fwdStep P) (fwdFin P) (.reg pc 1 .entry br') _ = _
    rw [scan_fwd_reg_unchanged P pc 1 br' (reg 1) _ (hother' 1 (by decide))]
    change encReg p' ++ (encReg (reg 1) ++ scan (fwdStep P) (fwdFin P) (.reg pc 2 .entry br') _) = _
    rw [scan_fwd_reg_unchanged P pc 2 br' (reg 2) _ (hother' 2 (by decide))]
    change encReg p' ++ (encReg (reg 1) ++ (encReg (reg 2) ++
      scan (fwdStep P) (fwdFin P) (.reg pc 3 .entry br') _)) = _
    rw [scan_fwd_reg_unchanged P pc 3 br' (reg 3) _ (hother' 3 (by decide))]
    change encReg p' ++ (encReg (reg 1) ++ (encReg (reg 2) ++ (encReg (reg 3) ++
      scan (fwdStep P) (fwdFin P) (.out pc br') o))) = _
    rw [scan_fwd_out]; simp
  · change ∀ rest, scan (fwdStep P) (fwdFin P) (.reg pc 1 .entry br) (encReg (reg 1) ++ rest) =
      encReg p' ++ scan (fwdStep P) (fwdFin P) (nextReg pc 1 br') rest at hi
    rw [scan_fwd_reg_unchanged P pc 0 br (reg 0) _ (hother 0 (by decide))]
    change encReg (reg 0) ++ scan (fwdStep P) (fwdFin P) (.reg pc 1 .entry br) _ = _
    rw [hi]
    change encReg (reg 0) ++ (encReg p' ++ scan (fwdStep P) (fwdFin P) (.reg pc 2 .entry br') _) = _
    rw [scan_fwd_reg_unchanged P pc 2 br' (reg 2) _ (hother' 2 (by decide))]
    change encReg (reg 0) ++ (encReg p' ++ (encReg (reg 2) ++
      scan (fwdStep P) (fwdFin P) (.reg pc 3 .entry br') _)) = _
    rw [scan_fwd_reg_unchanged P pc 3 br' (reg 3) _ (hother' 3 (by decide))]
    change encReg (reg 0) ++ (encReg p' ++ (encReg (reg 2) ++ (encReg (reg 3) ++
      scan (fwdStep P) (fwdFin P) (.out pc br') o))) = _
    rw [scan_fwd_out]; simp
  · change ∀ rest, scan (fwdStep P) (fwdFin P) (.reg pc 2 .entry br) (encReg (reg 2) ++ rest) =
      encReg p' ++ scan (fwdStep P) (fwdFin P) (nextReg pc 2 br') rest at hi
    rw [scan_fwd_reg_unchanged P pc 0 br (reg 0) _ (hother 0 (by decide))]
    change encReg (reg 0) ++ scan (fwdStep P) (fwdFin P) (.reg pc 1 .entry br) _ = _
    rw [scan_fwd_reg_unchanged P pc 1 br (reg 1) _ (hother 1 (by decide))]
    change encReg (reg 0) ++ (encReg (reg 1) ++
      scan (fwdStep P) (fwdFin P) (.reg pc 2 .entry br) _) = _
    rw [hi]
    change encReg (reg 0) ++ (encReg (reg 1) ++ (encReg p' ++
      scan (fwdStep P) (fwdFin P) (.reg pc 3 .entry br') _)) = _
    rw [scan_fwd_reg_unchanged P pc 3 br' (reg 3) _ (hother' 3 (by decide))]
    change encReg (reg 0) ++ (encReg (reg 1) ++ (encReg p' ++ (encReg (reg 3) ++
      scan (fwdStep P) (fwdFin P) (.out pc br') o))) = _
    rw [scan_fwd_out]; simp
  · change ∀ rest, scan (fwdStep P) (fwdFin P) (.reg pc 3 .entry br) (encReg (reg 3) ++ rest) =
      encReg p' ++ scan (fwdStep P) (fwdFin P) (nextReg pc 3 br') rest at hi
    rw [scan_fwd_reg_unchanged P pc 0 br (reg 0) _ (hother 0 (by decide))]
    change encReg (reg 0) ++ scan (fwdStep P) (fwdFin P) (.reg pc 1 .entry br) _ = _
    rw [scan_fwd_reg_unchanged P pc 1 br (reg 1) _ (hother 1 (by decide))]
    change encReg (reg 0) ++ (encReg (reg 1) ++
      scan (fwdStep P) (fwdFin P) (.reg pc 2 .entry br) _) = _
    rw [scan_fwd_reg_unchanged P pc 2 br (reg 2) _ (hother 2 (by decide))]
    change encReg (reg 0) ++ (encReg (reg 1) ++ (encReg (reg 2) ++
      scan (fwdStep P) (fwdFin P) (.reg pc 3 .entry br) _)) = _
    rw [hi]
    change encReg (reg 0) ++ (encReg (reg 1) ++ (encReg (reg 2) ++ (encReg p' ++
      scan (fwdStep P) (fwdFin P) (.out pc br') o))) = _
    rw [scan_fwd_out]; simp

private theorem regStepRaw_encState (P : Fin 128 → Instr) (s : RegState) :
    regStepRaw P (encState s) = encState (execInstr P s) := by
  rcases s with ⟨pc, inp, reg, out⟩
  have hinp_copy : ∀ (h : match P pc with | .readUnary _ _ _ => False | _ => True)
      (rest : List Bool),
      scan (fwdStep P) (fwdFin P) (.inp pc .start 0) (delimit inp ++ rest) =
        delimit inp ++ scan (fwdStep P) (fwdFin P) (.reg pc 0 .entry 0) rest := by
    intro h rest
    cases inp with
    | nil =>
      cases hP : P pc <;> simp only [hP] at h <;> simp [delimit, scan, fwdStep, hP]
    | cons b inp =>
      cases hP : P pc <;> simp only [hP] at h <;>
        simp [delimit, scan, fwdStep, hP, scan_fwd_inp_copy]
  unfold regStepRaw encState execInstr
  simp only [List.append_assoc]
  rw [scan_fwd_rd]
  cases hP : P pc with
  | halt =>
    rw [hinp_copy (by simp [hP])]
    have hr := scan_fwd_regs_copy P pc 0 reg out (fun _ => by simp [hP])
    simp only [List.append_assoc] at hr
    rw [hr]
    simp only [fwdFin, hP, ← List.append_assoc]
    rw [moveBackToFront7_eq]
    simp [List.append_assoc]
  | emit w q' =>
    rw [hinp_copy (by simp [hP])]
    have hr := scan_fwd_regs_copy P pc 0 reg out (fun _ => by simp [hP])
    simp only [List.append_assoc] at hr
    rw [hr]
    simp only [fwdFin, hP, ← List.append_assoc]
    rw [moveBackToFront7_eq]
    simp [List.append_assoc]
  | drain i wPos wZero qPos qZero =>
    rw [hinp_copy (by simp [hP])]
    cases hri : reg i with
    | mk a b =>
      cases a with
      | zero =>
        have hr := scan_fwd_reg_one P pc i 0 reg (b, 0) 0 out
          (fun j hj => by simp [hP, hj]) (fun j hj => by simp [hP, hj]) fun rest => by
            rw [hri]
            simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan,
              fwdStep, hP, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
            simpa [encReg, List.append_assoc] using scan_fwd_drainZeroB P pc i 0 b rest
        simp only [List.append_assoc] at hr
        rw [hr]
        simp only [fwdFin, hP, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, ← List.append_assoc]
        rw [moveBackToFront7_eq]
        simp [hri, List.append_assoc]
      | succ a =>
        have hr := scan_fwd_reg_one P pc i 0 reg (a, b + 1) 1 out
          (fun j hj => by simp [hP, hj]) (fun j hj => by simp [hP, hj]) fun rest => by
            rw [hri]
            have hdp := scan_fwd_drainPosA P pc i 1 a b rest
            simp only [encReg, List.replicate_succ, List.cons_append, scan, fwdStep, hP,
              ↓reduceIte, List.nil_append, List.append_assoc] at hdp ⊢
            exact hdp
        simp only [List.append_assoc] at hr
        rw [hr]
        simp only [fwdFin, hP, ↓reduceIte, ← List.append_assoc]
        rw [moveBackToFront7_eq]
        simp [hri, List.append_assoc]
  | addReg i k q' =>
    rw [hinp_copy (by simp [hP])]
    have hr := scan_fwd_reg_one P pc i 0 reg ((reg i).1 + k, (reg i).2) 0 out
      (fun j hj => by simp [hP, hj]) (fun j hj => by simp [hP, hj]) fun rest => by
        rcases hri : reg i with ⟨a, b⟩
        cases a with
        | zero =>
          simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan,
            fwdStep, hP, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.append_assoc,
            scan_fwd_copyB]
        | succ a =>
          have hc := scan_fwd_copyA P pc i 0 a b rest
          simp only [encReg, List.append_assoc, List.cons_append] at hc
          simp only [encReg, List.replicate_succ, List.cons_append, scan, fwdStep, hP, ↓reduceIte,
            List.append_assoc]
          rw [hc, show a + 1 + k = k + (a + 1) by omega, List.replicate_add, List.replicate_succ]
          simp [List.append_assoc]
    simp only [List.append_assoc] at hr
    rw [hr]
    simp only [fwdFin, hP, ← List.append_assoc]
    rw [moveBackToFront7_eq]
    simp [List.append_assoc]
  | clearReg i q' =>
    rw [hinp_copy (by simp [hP])]
    have hr := scan_fwd_reg_one P pc i 0 reg (0, 0) 0 out
      (fun j hj => by simp [hP, hj]) (fun j hj => by simp [hP, hj]) fun rest => by
        rcases hri : reg i with ⟨a, b⟩
        cases a with
        | zero =>
          simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan,
            fwdStep, hP, Bool.false_eq_true, ↓reduceIte, List.append_assoc, scan_fwd_clearB]
        | succ a =>
          have hc := scan_fwd_clearA P pc i 0 a b rest
          simp only [encReg, List.replicate_succ, List.cons_append, scan, fwdStep, hP, ↓reduceIte,
            List.nil_append, List.append_assoc] at hc ⊢
          exact hc
    simp only [List.append_assoc] at hr
    rw [hr]
    simp only [fwdFin, hP, ← List.append_assoc]
    rw [moveBackToFront7_eq]
    simp [List.append_assoc]
  | readUnary i qFalse qNil =>
    cases inp with
    | nil =>
      simp only [delimit, List.cons_append, List.nil_append, scan, fwdStep, hP,
        Bool.false_eq_true, ↓reduceIte]
      have hr := scan_fwd_regs_copy P pc 2 reg out (fun _ => by simp [hP])
      simp only [List.append_assoc] at hr
      rw [hr]
      simp only [fwdFin, hP, ↓reduceIte, ← List.append_assoc, ← List.cons_append]
      rw [moveBackToFront7_eq]
      simp [List.append_assoc]
    | cons b rest =>
      cases b with
      | false =>
        simp only [delimit, List.cons_append, scan, fwdStep, hP, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, scan_fwd_inp_copy]
        have hr := scan_fwd_regs_copy P pc 0 reg out (fun _ => by simp [hP])
        simp only [List.append_assoc] at hr
        rw [hr]
        simp only [fwdFin, hP, show (0 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 1 by decide,
          ↓reduceIte, ← List.append_assoc]
        rw [moveBackToFront7_eq]
        simp [List.append_assoc]
      | true =>
        simp only [delimit, List.cons_append, scan, fwdStep, hP, ↓reduceIte, List.nil_append,
          scan_fwd_inp_copy]
        have hr := scan_fwd_reg_one P pc i 1 reg ((reg i).1 + 1, (reg i).2) 1 out
          (fun j hj => by simp [hP, hj]) (fun j hj => by simp [hP, hj]) fun rest' => by
            rcases hri : reg i with ⟨a, b⟩
            cases a with
            | zero =>
              simp only [encReg, List.replicate_zero, List.nil_append, List.cons_append, scan,
                fwdStep, hP, Bool.false_eq_true, and_self, ↓reduceIte, Nat.zero_add,
                List.replicate_one, List.append_assoc, scan_fwd_copyB]
            | succ a =>
              have hc := scan_fwd_copyA P pc i 1 a b rest'
              simp only [encReg, List.append_assoc, List.cons_append] at hc
              simp only [encReg, List.replicate_succ, List.cons_append, scan, fwdStep, hP,
                and_self, ↓reduceIte, List.append_assoc]
              rw [hc]
              rfl
        simp only [List.append_assoc] at hr
        rw [hr]
        simp only [fwdFin, hP, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, ← List.append_assoc]
        rw [moveBackToFront7_eq]
        simp [List.append_assoc]

private theorem regStepRaw_iterate_encState (P : Fin 128 → Instr) (k : ℕ) (s : RegState) :
    (regStepRaw P)^[k] (encState s) = encState ((execInstr P)^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, regStepRaw_encState, ih]

/-! ### Extracting `out` from an encoded `RegState` and `polyRun` -/

private inductive ExtQ
  | pc (i : Fin 7)
  | inpM | inpP
  | regZ (k : Fin 8)
  | out
  deriving DecidableEq

private def extQEquiv : ExtQ ≃ Fin 7 ⊕ Bool ⊕ Fin 8 ⊕ Unit where
  toFun
    | .pc i => .inl i | .inpM => .inr (.inl false) | .inpP => .inr (.inl true)
    | .regZ k => .inr (.inr (.inl k)) | .out => .inr (.inr (.inr ()))
  invFun
    | .inl i => .pc i | .inr (.inl false) => .inpM | .inr (.inl true) => .inpP
    | .inr (.inr (.inl k)) => .regZ k | .inr (.inr (.inr ())) => .out
  left_inv | .pc _ => rfl | .inpM => rfl | .inpP => rfl | .regZ _ => rfl | .out => rfl
  right_inv
    | .inl _ => rfl | .inr (.inl false) => rfl | .inr (.inl true) => rfl
    | .inr (.inr (.inl _)) => rfl | .inr (.inr (.inr ())) => rfl

private instance instFintypeExtQ : Fintype ExtQ := Fintype.ofEquiv _ extQEquiv.symm

private def extStep : ExtQ → Bool → ExtQ × List Bool
  | .pc i, _ => if h : i.1 < 6 then (.pc ⟨i.1 + 1, by omega⟩, []) else (.inpM, [])
  | .inpM, b => if b then (.inpP, []) else (.regZ 0, [])
  | .inpP, _ => (.inpM, [])
  | .regZ k, b =>
    if b then (.regZ k, [])
    else if h : k.1 < 7 then (.regZ ⟨k.1 + 1, by omega⟩, []) else (.out, [])
  | .out, b => (.out, [b])

private def extractOut : List Bool → List Bool := scan extStep (fun _ => []) (.pc 0)

private theorem polyExtractOut : IsPolyTime extractOut := polyScan extStep (fun _ => []) (.pc 0)

private theorem extractOut_encState (s : RegState) : extractOut (encState s) = s.out := by
  have hout : ∀ o, scan extStep (fun _ => []) .out o = o := fun o => by
    induction o with | nil => rfl | cons b o ih => simp [scan, extStep, ih]
  have hrep : ∀ (k : Fin 8) (a : ℕ) (r : List Bool),
      scan extStep (fun _ => []) (.regZ k) (List.replicate a true ++ false :: r) =
        scan extStep (fun _ => [])
          (if h : k.1 < 7 then .regZ ⟨k.1 + 1, by omega⟩ else .out) r := by
    intro k a r
    induction a with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, scan, extStep,
        Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    | succ a ih => simp [List.replicate_succ, scan, extStep, ih]
  have hreg : ∀ (k : Fin 8) (hk : k.1 + 1 < 8) (p : ℕ × ℕ) (r : List Bool),
      scan extStep (fun _ => []) (.regZ k) (encReg p ++ r) =
        scan extStep (fun _ => [])
          (if h : k.1 + 1 < 7 then .regZ ⟨k.1 + 2, by omega⟩ else .out) r := by
    intro k hk ⟨a, b⟩ r
    simp only [encReg, List.append_assoc, List.cons_append]
    rw [hrep k a, dite_eq_left (by omega), hrep ⟨k.1 + 1, by omega⟩ b]
    split_ifs <;> rfl
  have hinp : ∀ (l r : List Bool),
      scan extStep (fun _ => []) .inpM (delimit l ++ r) =
        scan extStep (fun _ => []) (.regZ 0) r := by
    intro l r
    induction l with | nil => rfl | cons b l ih => simp [delimit, scan, extStep, ih]
  rcases s with ⟨pc, inp, reg, out⟩
  unfold extractOut encState
  simp only [List.append_assoc]
  have hpc : ∀ r, scan extStep (fun _ => []) (.pc 0) (enc7 pc ++ r) =
      scan extStep (fun _ => []) .inpM r := fun r => by
    simp [enc7, scan, extStep]
  rw [hpc, hinp]
  rw [hreg 0 (by decide) (reg 0), dite_eq_left (by decide)]
  change scan extStep (fun _ => []) (.regZ 2) _ = out
  rw [hreg 2 (by decide) (reg 1), dite_eq_left (by decide)]
  change scan extStep (fun _ => []) (.regZ 4) _ = out
  rw [hreg 4 (by decide) (reg 2), dite_eq_left (by decide)]
  change scan extStep (fun _ => []) (.regZ 6) _ = out
  rw [hreg 6 (by decide) (reg 3), dite_eq_right (by decide)]
  exact hout out

private def padQuad (x : List Bool) : List Bool :=
  List.replicate ((x.length + 167) ^ 4) false

private theorem polyPadQuad : IsPolyTime padQuad := by
  have heq : (fun x : List Bool =>
      List.replicate (((Polynomial.X + Polynomial.C 167) ^ 4 : Polynomial ℕ).eval x.length) false) =
      padQuad := by
    funext x
    simp [padQuad]
  exact heq ▸ MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize _

private theorem length_padQuad (x : List Bool) : (padQuad x).length = (x.length + 167) ^ 4 :=
  List.length_replicate

private def runPadded (P : Fin 128 → Instr) (mkInit : List Bool → List Bool)
    (x : List Bool) : List Bool :=
  let s₀ := mkInit x ++ delimit (padQuad x)
  afterFrame (extractOut ((regStepRaw P)^[(bitEncode s₀).length + 1] s₀))

private theorem polyRunPadded (P : Fin 128 → Instr) {mkInit : List Bool → List Bool}
    (hinit : IsPolyTime mkInit) : IsPolyTime (runPadded P mkInit) := by
  have hs0 : IsPolyTime fun x => mkInit x ++ delimit (padQuad x) :=
    polyAppend hinit (polyPadQuad.comp polyDelimit)
  have hit : IsPolyTime fun s => (regStepRaw P)^[(bitEncode s).length + 1] s :=
    (polyRegStepRaw P).iterate (3 * (2 * progBound P + 10)) fun s => by
      rw [length_bitEncode_bits, length_bitEncode_bits]
      have h := length_regStepRaw_le P s
      omega
  exact ((hs0.comp hit).comp polyExtractOut).comp polyAfterFrame

private theorem runPadded_eq (P : Fin 128 → Instr) {mkInit : List Bool → List Bool}
    {x : List Bool} {pc₀ : Fin 128} {inp₀ : List Bool} {reg₀ : Fin 4 → ℕ × ℕ}
    {s₁ : RegState} {steps : ℕ}
    (hmk : mkInit x ++ delimit (padQuad x) = encState ⟨pc₀, inp₀, reg₀, delimit (padQuad x)⟩)
    (hrun : (execInstr P)^[steps] ⟨pc₀, inp₀, reg₀, delimit (padQuad x)⟩ = s₁)
    (hhalt : P s₁.pc = .halt)
    (hsteps : steps ≤ 1000 * (x.length + 1) ^ 3) :
    runPadded P mkInit x = afterFrame s₁.out := by
  unfold runPadded
  dsimp only
  rw [hmk]
  set init : RegState := ⟨pc₀, inp₀, reg₀, delimit (padQuad x)⟩
  have hbound : steps ≤ (bitEncode (encState init)).length + 1 := by
    have hq : 6 * (x.length + 167) ^ 4 ≤ (bitEncode (encState init)).length := by
      rw [length_bitEncode_bits]
      have h1 : 2 * (padQuad x).length ≤ (encState init).length := by
        simp only [encState, init, List.length_append, length_delimit]
        omega
      rw [length_padQuad] at h1
      omega
    have hpoly : 1000 * (x.length + 1) ^ 3 ≤ 6 * (x.length + 167) ^ 4 := by
      have h1 : (x.length + 1) ^ 3 ≤ (x.length + 167) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc 1000 * (x.length + 1) ^ 3
          ≤ 6 * (x.length + 167) * (x.length + 167) ^ 3 := Nat.mul_le_mul (by omega) h1
        _ = 6 * (x.length + 167) ^ 4 := by ring
    omega
  rw [regStepRaw_iterate_encState]
  have heq : (execInstr P)^[(bitEncode (encState init)).length + 1] init = s₁ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbound
    rw [hd, Nat.add_comm, Function.iterate_add_apply, hrun,
      Function.iterate_fixed (by simp [execInstr, hhalt]) d]
  rw [heq, extractOut_encState]

/-! ### Edge templates compiled to `RegProg` -/

private def d1 (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

private def d2 (l : List Bool) : List Bool := l.flatMap fun b => [true, true, true, b]

private theorem d1_d1 (l : List Bool) : d1 (d1 l) = d2 l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change d1 ([true, b] ++ d1 l) = [true, true, true, b] ++ d2 l
    rw [d1, List.flatMap_append]
    exact congrArg ([true, true, true, b] ++ ·) ih

private theorem d1_replicate_true (k : ℕ) :
    d1 (List.replicate k true) = List.replicate (2 * k) true := by
  rw [d1, List.flatMap_replicate, show [true, true] = List.replicate 2 true from rfl,
    List.flatten_replicate_replicate, Nat.mul_comm]

private theorem d2_replicate_true (k : ℕ) :
    d2 (List.replicate k true) = List.replicate (4 * k) true := by
  rw [d2, List.flatMap_replicate, show [true, true, true, true] = List.replicate 4 true from rfl,
    List.flatten_replicate_replicate, Nat.mul_comm]

private def pairBits (t₁ : Tag) (a₁ b₁ : ℕ) (t₂ : Tag) (a₂ b₂ : ℕ) : List Bool :=
  d2 t₁.bits ++ List.replicate (4 * a₁) true ++ [true, true, true, false] ++
    List.replicate (4 * b₁) true ++ [true, true, true, true, true, false] ++
    d1 t₂.bits ++ List.replicate (2 * a₂) true ++ [true, false] ++
    List.replicate (2 * b₂) true ++ [true, true, false]

private theorem delimit_bitEncode_vtx_pair (t₁ : Tag) (a₁ b₁ : ℕ) (t₂ : Tag) (a₂ b₂ : ℕ) :
    delimit (bitEncode (vtx t₁ a₁ b₁, vtx t₂ a₂ b₂)) = pairBits t₁ a₁ b₁ t₂ a₂ b₂ := by
  have hd1a (l₁ l₂ : List Bool) : d1 (l₁ ++ l₂) = d1 l₁ ++ d1 l₂ := List.flatMap_append
  have hd2a (l₁ l₂ : List Bool) : d2 (l₁ ++ l₂) = d2 l₁ ++ d2 l₂ := List.flatMap_append
  have hd1c (b : Bool) (l : List Bool) : d1 (b :: l) = [true, b] ++ d1 l := rfl
  have hd2c (b : Bool) (l : List Bool) : d2 (b :: l) = [true, true, true, b] ++ d2 l := rfl
  have hde (l : List Bool) : delimit l = d1 l ++ [false] := Cslib.Complexity.Karp.Emit3.delimit_eq l
  change delimit (delimit (bitEncode (vtx t₁ a₁ b₁)) ++ bitEncode (vtx t₂ a₂ b₂)) = _
  rw [bitEncode_vtx, bitEncode_vtx, hde, hd1a, hde, hd1a, d1_d1]
  simp only [vtxBits, hd2a, hd1a, hd2c, hd1c, d2_replicate_true, d1_replicate_true]
  simp only [pairBits, d1, d2, List.flatMap_nil, List.append_nil, List.append_assoc,
    List.cons_append, List.nil_append]

private structure EdgeTmpl where
  t1 : Tag
  a1 : Option (Fin 4)
  a1Off : ℕ
  b1 : Option (Fin 4)
  b1Off : ℕ
  t2 : Tag
  a2 : Option (Fin 4)
  a2Off : ℕ
  b2 : Option (Fin 4)
  b2Off : ℕ

private def EdgeTmpl.eval (e : EdgeTmpl) (r : Fin 4 → ℕ) : ℕ × ℕ :=
  let g (o : Option (Fin 4)) (off : ℕ) := off + (o.map r).getD 0
  (vtx e.t1 (g e.a1 e.a1Off) (g e.b1 e.b1Off), vtx e.t2 (g e.a2 e.a2Off) (g e.b2 e.b2Off))

private def drainOrEmit (o : Option (Fin 4)) (wStep wDone : List Bool)
    (self next : Fin 128) : Instr :=
  match o with
  | some i => .drain i wStep wDone self next
  | none => .emit wDone next

private def emitTmplInstr (e : EdgeTmpl) (base : ℕ) (sub : Fin 5) (after : Fin 128) : Instr :=
  let q (k : ℕ) : Fin 128 := ⟨(base + k) % 128, Nat.mod_lt _ (by decide)⟩
  match sub with
  | 0 => .emit (d2 e.t1.bits ++ List.replicate (4 * e.a1Off) true) (q 1)
  | 1 => drainOrEmit e.a1 [true, true, true, true]
      ([true, true, true, false] ++ List.replicate (4 * e.b1Off) true) (q 1) (q 2)
  | 2 => drainOrEmit e.b1 [true, true, true, true]
      ([true, true, true, true, true, false] ++ d1 e.t2.bits ++ List.replicate (2 * e.a2Off) true)
      (q 2) (q 3)
  | 3 => drainOrEmit e.a2 [true, true]
      ([true, false] ++ List.replicate (2 * e.b2Off) true) (q 3) (q 4)
  | 4 => drainOrEmit e.b2 [true, true] [true, true, false] (q 4) after

private def compileTmpls (tmpls : List EdgeTmpl) (base : ℕ) (after : Fin 128)
    (pc : Fin 128) : Option Instr :=
  if h1 : base ≤ pc.1 ∧ pc.1 < base + 5 * tmpls.length then
    let idx := (pc.1 - base) / 5
    let sub : Fin 5 := ⟨(pc.1 - base) % 5, Nat.mod_lt _ (by decide)⟩
    let next : Fin 128 :=
      if idx + 1 < tmpls.length then ⟨(base + 5 * (idx + 1)) % 128, Nat.mod_lt _ (by decide)⟩
      else after
    match tmpls[idx]? with
    | some e => some (emitTmplInstr e (base + 5 * idx) sub next)
    | none => none
  else none

private theorem exec_drain_full (P : Fin 128 → Instr) (self next : Fin 128) (i : Fin 4)
    (wStep wDone : List Bool) (inp out : List Bool) (reg : Fin 4 → ℕ × ℕ) (a : ℕ)
    (hP : P self = .drain i wStep wDone self next) (hreg : reg i = (a, 0)) :
    (execInstr P)^[a + 1] ⟨self, inp, reg, out⟩ =
      ⟨next, inp, reg, out ++ (List.replicate a wStep).flatten ++ wDone⟩ := by
  have haux : ∀ k b o,
      (execInstr P)^[k + 1] ⟨self, inp, update reg i (k, b), o⟩ =
        ⟨next, inp, update reg i (k + b, 0), o ++ (List.replicate k wStep).flatten ++ wDone⟩ := by
    intro k
    induction k with
    | zero =>
      intro b o
      simp [execInstr, hP]
    | succ k ih =>
      intro b o
      rw [Function.iterate_succ_apply]
      have hstep : execInstr P ⟨self, inp, update reg i (k + 1, b), o⟩ =
          ⟨self, inp, update reg i (k, b + 1), o ++ wStep⟩ := by
        simp [execInstr, hP]
      rw [hstep, ih (b + 1) (o ++ wStep)]
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
      congr 3; omega
  have h0 := haux a 0 out
  have hupd : update reg i (a, 0) = reg := by
    funext j; by_cases hj : j = i <;> simp [hj, hreg]
  simpa [hupd] using h0

private theorem exec_drainOrEmit (P : Fin 128 → Instr) (o : Option (Fin 4))
    (wStep wDone : List Bool) (self next : Fin 128) (inp out : List Bool)
    (reg : Fin 4 → ℕ × ℕ) (hzero : ∀ i, o = some i → (reg i).2 = 0)
    (hP : P self = drainOrEmit o wStep wDone self next) :
    (execInstr P)^[(o.map fun j => (reg j).1).getD 0 + 1] ⟨self, inp, reg, out⟩ =
      ⟨next, inp, reg,
        out ++ (List.replicate ((o.map fun j => (reg j).1).getD 0) wStep).flatten ++ wDone⟩ := by
  cases o with
  | none =>
    simp only [drainOrEmit] at hP
    simp [execInstr, hP]
  | some i =>
    simp only [drainOrEmit] at hP
    exact exec_drain_full P self next i wStep wDone inp out reg (reg i).1 hP
      (Prod.ext rfl (hzero i rfl))

private def EdgeTmpl.uses (e : EdgeTmpl) (i : Fin 4) : Prop :=
  e.a1 = some i ∨ e.b1 = some i ∨ e.a2 = some i ∨ e.b2 = some i

private theorem exec_emitTmpl (P : Fin 128 → Instr) (e : EdgeTmpl) (base : ℕ) (after : Fin 128)
    (hbase : base + 5 ≤ 128)
    (hP : ∀ sub : Fin 5, P ⟨base + sub.1, by omega⟩ = emitTmplInstr e base sub after)
    (inp out : List Bool) (reg : Fin 4 → ℕ × ℕ)
    (hzero : ∀ i, e.uses i → (reg i).2 = 0) :
    let r : Fin 4 → ℕ := fun j => (reg j).1
    ∃ k ≤ (e.a1.map r).getD 0 + (e.b1.map r).getD 0 + (e.a2.map r).getD 0 +
        (e.b2.map r).getD 0 + 5,
      (execInstr P)^[k] ⟨⟨base, by omega⟩, inp, reg, out⟩ =
        ⟨after, inp, reg, out ++ delimit (bitEncode (e.eval r))⟩ := by
  intro r
  have hmod : ∀ (j : ℕ) (hj : j < 5),
      (⟨(base + j) % 128, Nat.mod_lt _ (by decide)⟩ : Fin 128) = ⟨base + j, by omega⟩ :=
    fun j hj => Fin.ext (Nat.mod_eq_of_lt (by omega))
  let o0 := out ++ d2 e.t1.bits ++ List.replicate (4 * e.a1Off) true
  have h0 : execInstr P ⟨⟨base, by omega⟩, inp, reg, out⟩ =
      ⟨⟨base + 1, by omega⟩, inp, reg, o0⟩ := by
    have hp0 : P ⟨base, by omega⟩ = emitTmplInstr e base 0 after := by simpa using hP 0
    simp [execInstr, hp0, emitTmplInstr, hmod 1 (by decide), o0, List.append_assoc]
  have h1 := exec_drainOrEmit P e.a1 [true, true, true, true]
    ([true, true, true, false] ++ List.replicate (4 * e.b1Off) true)
    ⟨base + 1, by omega⟩ ⟨base + 2, by omega⟩ inp o0 reg
    (fun i hi => hzero i (Or.inl hi))
    (by simpa [emitTmplInstr, hmod 1 (by decide), hmod 2 (by decide)] using hP 1)
  let o1 := o0 ++ (List.replicate ((e.a1.map r).getD 0) [true, true, true, true]).flatten ++
    ([true, true, true, false] ++ List.replicate (4 * e.b1Off) true)
  have h2 := exec_drainOrEmit P e.b1 [true, true, true, true]
    ([true, true, true, true, true, false] ++ d1 e.t2.bits ++ List.replicate (2 * e.a2Off) true)
    ⟨base + 2, by omega⟩ ⟨base + 3, by omega⟩ inp o1 reg
    (fun i hi => hzero i (Or.inr (Or.inl hi)))
    (by simpa [emitTmplInstr, hmod 2 (by decide), hmod 3 (by decide)] using hP 2)
  let o2 := o1 ++ (List.replicate ((e.b1.map r).getD 0) [true, true, true, true]).flatten ++
    ([true, true, true, true, true, false] ++ d1 e.t2.bits ++ List.replicate (2 * e.a2Off) true)
  have h3 := exec_drainOrEmit P e.a2 [true, true]
    ([true, false] ++ List.replicate (2 * e.b2Off) true)
    ⟨base + 3, by omega⟩ ⟨base + 4, by omega⟩ inp o2 reg
    (fun i hi => hzero i (Or.inr (Or.inr (Or.inl hi))))
    (by simpa [emitTmplInstr, hmod 3 (by decide), hmod 4 (by decide)] using hP 3)
  let o3 := o2 ++ (List.replicate ((e.a2.map r).getD 0) [true, true]).flatten ++
    ([true, false] ++ List.replicate (2 * e.b2Off) true)
  have h4 := exec_drainOrEmit P e.b2 [true, true] [true, true, false]
    ⟨base + 4, by omega⟩ after inp o3 reg
    (fun i hi => hzero i (Or.inr (Or.inr (Or.inr hi))))
    (by simpa [emitTmplInstr, hmod 4 (by decide)] using hP 4)
  let n1 := (e.a1.map r).getD 0 + 1
  let n2 := (e.b1.map r).getD 0 + 1
  let n3 := (e.a2.map r).getD 0 + 1
  let n4 := (e.b2.map r).getD 0 + 1
  refine ⟨n4 + (n3 + (n2 + (n1 + 1))), by omega, ?_⟩
  rw [Function.iterate_add_apply (execInstr P) n4, Function.iterate_add_apply (execInstr P) n3,
    Function.iterate_add_apply (execInstr P) n2, Function.iterate_add_apply (execInstr P) n1,
    Function.iterate_one, h0, h1, h2, h3, h4]
  have hf4 (k : ℕ) : (List.replicate k [true, true, true, true]).flatten =
      List.replicate (4 * k) true := by
    rw [show [true, true, true, true] = List.replicate 4 true from rfl,
      List.flatten_replicate_replicate, Nat.mul_comm]
  have hf2 (k : ℕ) : (List.replicate k [true, true]).flatten = List.replicate (2 * k) true := by
    rw [show [true, true] = List.replicate 2 true from rfl,
      List.flatten_replicate_replicate, Nat.mul_comm]
  simp only [o3, o2, o1, o0, hf4, hf2, EdgeTmpl.eval, delimit_bitEncode_vtx_pair, pairBits,
    Nat.mul_add, List.replicate_add, List.append_assoc]
  rfl

private theorem exec_compileTmpls (P : Fin 128 → Instr) (tmpls : List EdgeTmpl)
    (base : ℕ) (after : Fin 128) (hne : tmpls ≠ [])
    (hbase : base + 5 * tmpls.length ≤ 128)
    (hP : ∀ pc : Fin 128, ∀ inst, compileTmpls tmpls base after pc = some inst → P pc = inst)
    (inp out : List Bool) (reg : Fin 4 → ℕ × ℕ)
    (hzero : ∀ e ∈ tmpls, ∀ i, e.uses i → (reg i).2 = 0) :
    let r : Fin 4 → ℕ := fun j => (reg j).1
    ∃ k ≤ tmpls.length * (4 * (r 0 + r 1 + r 2 + r 3) + 5),
      (execInstr P)^[k] ⟨⟨base, by have := List.length_pos_of_ne_nil hne; omega⟩, inp,
        reg, out⟩ =
        ⟨after, inp, reg, out ++ bitEncode (tmpls.map (·.eval r))⟩ := by
  intro r
  have haux : ∀ i (hi : i ≤ tmpls.length) (o : List Bool),
      ∃ k ≤ (tmpls.length - i) * (4 * (r 0 + r 1 + r 2 + r 3) + 5),
        (execInstr P)^[k]
          ⟨if h : i < tmpls.length then ⟨base + 5 * i, by omega⟩ else after,
            inp, reg, o⟩ =
          ⟨after, inp, reg, o ++ bitEncode ((tmpls.drop i).map (·.eval r))⟩ := by
    intro i hi
    induction hrem : tmpls.length - i generalizing i with
    | zero =>
      intro o
      have heq : i = tmpls.length := by omega
      subst heq
      refine ⟨0, by simp, by simp [bitEncode_eq_flatMap]⟩
    | succ d ih =>
      intro o
      have hilt : i < tmpls.length := by omega
      set e := tmpls[i]
      let next : Fin 128 :=
        if h : i + 1 < tmpls.length then ⟨base + 5 * (i + 1), by omega⟩ else after
      have hp : ∀ sub : Fin 5, P ⟨base + 5 * i + sub.1, by omega⟩ =
          emitTmplInstr e (base + 5 * i) sub next := by
        intro sub
        apply hP
        unfold compileTmpls
        have h1 : base ≤ base + 5 * i + sub.1 ∧ base + 5 * i + sub.1 < base + 5 * tmpls.length :=
          ⟨by omega, by omega⟩
        rw [dite_eq_left h1]
        have hdiv : (base + 5 * i + sub.1 - base) / 5 = i := by omega
        have hmod : (base + 5 * i + sub.1 - base) % 5 = sub.1 := by omega
        simp only [hdiv, hmod, List.getElem?_eq_getElem hilt]
        have hnext : (if i + 1 < tmpls.length then
            ⟨(base + 5 * (i + 1)) % 128, Nat.mod_lt _ (by decide)⟩ else after) = next := by
          dsimp only [next]
          split_ifs with h
          · exact Fin.ext (Nat.mod_eq_of_lt (by omega))
          · rfl
        rw [hnext]
      obtain ⟨k1, hk1, hr1⟩ := exec_emitTmpl P e (base + 5 * i) next (by omega) hp inp o reg
        (hzero e (List.getElem_mem hilt))
      obtain ⟨k2, hk2, hr2⟩ :=
        ih (i + 1) (by omega) (by omega) (o ++ delimit (bitEncode (e.eval r)))
      have hbd : ∀ o' : Option (Fin 4), (o'.map r).getD 0 ≤ r 0 + r 1 + r 2 + r 3 := by
        intro o'; cases o' with
        | none => simp
        | some j => fin_cases j <;> simp <;> omega
      have hk1' : k1 ≤ 4 * (r 0 + r 1 + r 2 + r 3) + 5 := by
        have h1 := hbd e.a1; have h2 := hbd e.b1; have h3 := hbd e.a2; have h4 := hbd e.b2
        dsimp only [r] at h1 h2 h3 h4 hk1 ⊢
        omega
      refine ⟨k2 + k1, by rw [Nat.succ_mul]; omega, ?_⟩
      rw [dite_eq_left hilt, Function.iterate_add_apply, hr1]
      have hdrop : tmpls.drop i = e :: tmpls.drop (i + 1) := List.drop_eq_getElem_cons hilt
      rw [hdrop, List.map_cons, bitEncode_cons, ← List.append_assoc]
      exact hr2
  obtain ⟨k, hk, hr⟩ := haux 0 (Nat.zero_le _) out
  have hpos : 0 < tmpls.length := List.length_pos_of_ne_nil hne
  exact ⟨k, by simpa using hk, by simpa [hpos] using hr⟩

/-! #### Extracting graph parameters from `encodeE` and binary conversion -/

private theorem length_edgeBits_ge (es : List (ℕ × ℕ)) :
    2 * es.length ≤ (edgeBits es).length := by
  induction es with
  | nil => simp [edgeBits]
  | cons e es ih =>
    simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem length_encodeE_bounds (n : ℕ) (es : List (ℕ × ℕ)) :
    n ≤ (encodeE n es).length ∧ es.length ≤ (encodeE n es).length := by
  have h1 := length_edgeBits_ge es
  simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

private def extractNStep : Bool → Bool → Bool × List Bool
  | false, true => (false, [true])
  | false, false => (true, [])
  | true, _ => (true, [])

private def extractN : List Bool → List Bool := scan extractNStep (fun _ => []) false

private theorem polyExtractN : IsPolyTime extractN := polyScan extractNStep (fun _ => []) false

private theorem extractN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractN (encodeE n es) = List.replicate n true := by
  have htrue : ∀ l, scan extractNStep (fun _ => []) true l = [] := fun l => by
    induction l with | nil => rfl | cons b l ih => simpa [scan, extractNStep] using ih
  have hrep : ∀ k r, scan extractNStep (fun _ => []) false (List.replicate k true ++ false :: r) =
      List.replicate k true := fun k r => by
    induction k with
    | zero => simpa [scan, extractNStep] using htrue r
    | succ k ih => simp [List.replicate_succ, scan, extractNStep, ih]
  exact hrep n (edgeBits es)

private def extractEdgeBitsStep : Bool → Bool → Bool × List Bool
  | false, true => (false, [])
  | false, false => (true, [])
  | true, b => (true, [b])

private def extractEdgeBits : List Bool → List Bool :=
  scan extractEdgeBitsStep (fun _ => []) false

private theorem polyExtractEdgeBits : IsPolyTime extractEdgeBits :=
  polyScan extractEdgeBitsStep (fun _ => []) false

private theorem extractEdgeBits_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    extractEdgeBits (encodeE n es) = edgeBits es := by
  have hcp : ∀ l, scan extractEdgeBitsStep (fun _ => []) true l = l := fun l => by
    induction l with | nil => rfl | cons b l ih => simp [scan, extractEdgeBitsStep, ih]
  have hrep : ∀ k r,
      scan extractEdgeBitsStep (fun _ => []) false (List.replicate k true ++ false :: r) = r :=
    fun k r => by
      induction k with
      | zero => simpa [scan, extractEdgeBitsStep] using hcp r
      | succ k ih => simp [List.replicate_succ, scan, extractEdgeBitsStep, ih]
  exact hrep n (edgeBits es)

private def linGraphStep (a b : ℕ) : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, List.replicate a true)
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (2, [])
  | 2, false => (1, List.replicate b true)

private def linGraphScan (a b : ℕ) : List Bool → List Bool :=
  scan (linGraphStep a b) (fun _ => []) 0

private theorem polyLinGraphScan (a b : ℕ) : IsPolyTime (linGraphScan a b) :=
  polyScan (linGraphStep a b) (fun _ => []) 0

private theorem linGraphScan_encodeE (a b n : ℕ) (es : List (ℕ × ℕ)) :
    linGraphScan a b (encodeE n es) = List.replicate (a * n + b * es.length) true := by
  have hskip1 : ∀ k r,
      scan (linGraphStep a b) (fun _ => []) 1 (List.replicate k true ++ false :: r) =
      scan (linGraphStep a b) (fun _ => []) 2 r := fun k r => by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, scan, linGraphStep] using ih
  have hskip2 : ∀ k r,
      scan (linGraphStep a b) (fun _ => []) 2 (List.replicate k true ++ false :: r) =
      List.replicate b true ++ scan (linGraphStep a b) (fun _ => []) 1 r := fun k r => by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, scan, linGraphStep] using ih
  have hedges : ∀ l, scan (linGraphStep a b) (fun _ => []) 1 (edgeBits l) =
      List.replicate (b * l.length) true := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append]
      rw [hskip1, hskip2]
      exact (congrArg (List.replicate b true ++ ·) ih).trans (by
        rw [← List.replicate_add]
        congr 1
        simp only [List.length_cons, Nat.mul_succ]; omega)
  have h0 : ∀ k r, scan (linGraphStep a b) (fun _ => []) 0 (List.replicate k true ++ false :: r) =
      List.replicate (a * k) true ++ scan (linGraphStep a b) (fun _ => []) 1 r := fun k r => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, scan, linGraphStep, ih,
        Nat.mul_succ, Nat.add_comm (a * k) a, List.replicate_add, List.append_assoc]
  unfold linGraphScan
  rw [encodeE_eq, h0, hedges, List.replicate_add]

private def extractM : List Bool → List Bool := linGraphScan 0 1
private def extractR : List Bool → List Bool := linGraphScan 1 3
private def emitLinearK : List Bool → List Bool := linGraphScan 12 21

private def emitN (x : List Bool) : List Bool :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => List.replicate 7 false ++ [true]) ()
    (extractR x)

private theorem polyEmitN : IsPolyTime emitN :=
  (polyLinGraphScan 1 3).comp
    (polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => List.replicate 7 false ++ [true]) ())

private theorem emitN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitN (encodeE n es) = bitEncode (targetN n es.length) := by
  have hscan : ∀ k, scan (fun (_ : Unit) _ => ((), [false]))
      (fun _ => List.replicate 7 false ++ [true]) () (List.replicate k true) =
      List.replicate (k + 7) false ++ [true] := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change [false] ++ scan _ _ () (List.replicate k true) =
        List.replicate (k + 1 + 7) false ++ [true]
      rw [ih, show k + 1 + 7 = (k + 7) + 1 by omega, List.replicate_succ]
      rfl
  unfold emitN extractR targetN
  rw [linGraphScan_encodeE, one_mul, hscan]
  exact (Cslib.Complexity.Karp.Emit3.encodeNat_two_pow (n + 3 * es.length + 7)).symm

private def unaryToBin (u : List Bool) : List Bool :=
  Computability.encodeNat u.length

private theorem polyUnaryToBin : IsPolyTime unaryToBin := by
  let c := Cslib.Complexity.PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    unaryToBin (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ :=
    Cslib.Complexity.PolynomialEncoding.UnaryNat.run_raw x.length [] false S
      (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa [unaryToBin] using ho⟩

/-! #### Instantiating the 6 polynomial-time register programs -/

private theorem regState_eq {p₁ p₂ : Fin 128} {i₁ i₂ o₁ o₂ : List Bool}
    {r₁ r₂ : Fin 4 → ℕ × ℕ} (hp : p₁ = p₂) (hi : i₁ = i₂)
    (hr : ∀ j, r₁ j = r₂ j) (ho : o₁ = o₂) :
    RegState.mk p₁ i₁ r₁ o₁ = RegState.mk p₂ i₂ r₂ o₂ := by
  subst hp hi ho; congr; exact funext hr

private def mkInitRegs (inp r0 r1 r2 r3 : List Bool → List Bool) (x : List Bool) : List Bool :=
  enc7 0 ++ delimit (inp x) ++ r0 x ++ [false, false] ++ r1 x ++ [false, false] ++
    r2 x ++ [false, false] ++ r3 x ++ [false, false]

private theorem polyMkInitRegs {inp r0 r1 r2 r3 : List Bool → List Bool}
    (hi : IsPolyTime inp) (h0 : IsPolyTime r0) (h1 : IsPolyTime r1)
    (h2 : IsPolyTime r2) (h3 : IsPolyTime r3) :
    IsPolyTime (mkInitRegs inp r0 r1 r2 r3) := by
  have hff : IsPolyTime fun _ : List Bool => [false, false] := polyConst [false, false]
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (polyAppend (polyAppend (polyConst (enc7 0)) (hi.comp polyDelimit)) h0) hff) h1) hff) h2) hff)
    h3) hff

private theorem mkInitRegs_eq {inp r0 r1 r2 r3 : List Bool → List Bool} {x : List Bool}
    {a0 a1 a2 a3 : ℕ}
    (h0 : r0 x = List.replicate a0 true) (h1 : r1 x = List.replicate a1 true)
    (h2 : r2 x = List.replicate a2 true) (h3 : r3 x = List.replicate a3 true) :
    mkInitRegs inp r0 r1 r2 r3 x ++ delimit (padQuad x) =
      encState ⟨0, inp x,
        fun | 0 => (a0, 0) | 1 => (a1, 0) | 2 => (a2, 0) | 3 => (a3, 0),
        delimit (padQuad x)⟩ := by
  simp [mkInitRegs, h0, h1, h2, h3, encState, encReg, List.append_assoc]

/-! ##### 1. `progMul` for `6 * n * m` and `emitK` -/

private def progMul : Fin 128 → Instr
  | 0 => .drain 0 [] [] 1 2
  | 1 => .drain 1 [true, true, true, true, true, true] [] 1 0
  | _ => .halt

private def mkInitMul : List Bool → List Bool :=
  mkInitRegs (fun _ => []) extractN extractM (fun _ => []) (fun _ => [])

private def emitK (x : List Bool) : List Bool :=
  unaryToBin (emitLinearK x ++ runPadded progMul mkInitMul x)

private theorem polyEmitK : IsPolyTime emitK :=
  (polyAppend (polyLinGraphScan 12 21)
    (polyRunPadded progMul (polyMkInitRegs (polyConst []) polyExtractN
      (polyLinGraphScan 0 1) (polyConst []) (polyConst [])))).comp polyUnaryToBin

private theorem emitK_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitK (encodeE n es) = bitEncode (targetK n es.length) := by
  set m := es.length
  set x := encodeE n es
  have hmul : runPadded progMul mkInitMul x = List.replicate (6 * n * m) true := by
    have hmk := mkInitRegs_eq (inp := fun _ => []) (r0 := extractN) (r1 := extractM)
      (r2 := fun _ => []) (r3 := fun _ => []) (x := x)
      (a0 := n) (a1 := m) (a2 := 0) (a3 := 0)
      (extractN_encodeE n es) (by simpa [extractM] using linGraphScan_encodeE 0 1 n es) rfl rfl
    let regOf : ℕ → ℕ → Fin 4 → ℕ × ℕ
      | a, b, 0 => (a, b) | _, _, 1 => (m, 0) | _, _, 2 => (0, 0) | _, _, 3 => (0, 0)
    have hloop : ∀ a b o,
        (execInstr progMul)^[a * (m + 2) + 1] ⟨0, [], regOf a b, o⟩ =
          ⟨2, [], regOf (a + b) 0, o ++ List.replicate (6 * a * m) true⟩ := by
      intro a
      induction a with
      | zero =>
        intro b o
        simp only [Nat.zero_mul, Nat.zero_add, Function.iterate_one, execInstr, progMul,
          List.append_nil]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> rfl) (by simp)
      | succ a ih =>
        intro b o
        have hs0 : execInstr progMul ⟨0, [], regOf (a + 1) b, o⟩ =
            ⟨1, [], regOf a (b + 1), o⟩ := by
          simp only [execInstr, progMul, List.append_nil]
          exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [regOf]) rfl
        have hs1 := exec_drain_full progMul 1 0 1 [true, true, true, true, true, true] [] [] o
          (regOf a (b + 1)) m rfl rfl
        have h6 : (List.replicate m [true, true, true, true, true, true]).flatten =
            List.replicate (6 * m) true := by
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [List.replicate_succ, List.flatten_cons, ihm, show 6 * (m + 1) = 6 * m + 6 by omega]
            simp [List.replicate_succ]
        rw [h6, List.append_nil] at hs1
        let s1 := a * (m + 2) + 1
        let s2 := m + 1
        have hsteps : (a + 1) * (m + 2) + 1 = s1 + (s2 + 1) := by dsimp [s1, s2]; ring
        rw [hsteps, Function.iterate_add_apply (execInstr progMul) s1,
          Function.iterate_add_apply (execInstr progMul) s2, Function.iterate_one,
          hs0, hs1, ih (b + 1) (o ++ List.replicate (6 * m) true)]
        refine regState_eq rfl rfl (fun j => by fin_cases j <;> simp [regOf]; omega) ?_
        simp only [List.append_assoc, show 6 * (a + 1) * m = 6 * m + 6 * a * m by ring,
          List.replicate_add]
    have hrun := hloop n 0 (delimit (padQuad x))
    have hreg0 : (fun | 0 => (n, 0) | 1 => (m, 0) | 2 => (0, 0) | 3 => (0, 0) : Fin 4 → ℕ × ℕ) =
        regOf n 0 := by funext j; fin_cases j <;> rfl
    rw [hreg0] at hmk
    have hbd : n ≤ x.length ∧ m ≤ x.length := length_encodeE_bounds n es
    have hsteps : n * (m + 2) + 1 ≤ 1000 * (x.length + 1) ^ 3 := by
      have h1 : n * (m + 2) ≤ x.length * (x.length + 2) :=
        Nat.mul_le_mul hbd.1 (by omega)
      have h2 : x.length * (x.length + 2) + 1 ≤ (x.length + 1) ^ 3 := by
        calc x.length * (x.length + 2) + 1 = (x.length + 1) ^ 2 := by ring
          _ ≤ (x.length + 1) ^ 2 * (x.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (x.length + 1) ^ 3 := by ring
      omega
    have hhalt : progMul 2 = .halt := rfl
    unfold mkInitMul
    rw [runPadded_eq progMul hmk hrun hhalt hsteps]
    exact afterFrame_delimit (padQuad x) (List.replicate (6 * n * m) true)
  unfold emitK emitLinearK targetK unaryToBin
  rw [linGraphScan_encodeE, hmul, List.length_append, List.length_replicate, List.length_replicate]
  rfl

/-! ##### 2. Generic single-loop program (`progZ`, `progV`, `progE1`) -/

private def singleLoopProg (tmpls : List EdgeTmpl) (d2 : ℕ) : Fin 128 → Instr :=
  fun pc =>
    match pc.1 with
    | 0 => .drain 0 [] [] 10 4
    | 2 => .addReg 1 1 3
    | 3 => .addReg 2 d2 0
    | 4 => .halt
    | _ => (compileTmpls tmpls 10 2 pc).getD .halt

private theorem exec_singleLoop (tmpls : List EdgeTmpl) (d2 : ℕ)
    (hne : tmpls ≠ []) (hlen : 10 + 5 * tmpls.length ≤ 128)
    (huses : ∀ e ∈ tmpls, ¬ e.uses 0)
    (f : ℕ → ℕ → List (ℕ × ℕ))
    (hf : ∀ r : Fin 4 → ℕ, tmpls.map (·.eval r) = f (r 1) (r 2))
    (cnt c1 c2 : ℕ) (o : List Bool) :
    let P := singleLoopProg tmpls d2
    let mkReg (a b v1 v2 : ℕ) : Fin 4 → ℕ × ℕ :=
      fun | 0 => (a, b) | 1 => (v1, 0) | 2 => (v2, 0) | 3 => (0, 0)
    ∃ k ≤ cnt * (tmpls.length * (4 * (cnt + c1 + c2 + d2 * cnt) + 5) + 3) + 1,
      (execInstr P)^[k] ⟨0, [], mkReg cnt 0 c1 c2, o⟩ =
        ⟨4, [], mkReg cnt 0 (c1 + cnt) (c2 + d2 * cnt),
          o ++ bitEncode ((List.range cnt).flatMap fun i => f (c1 + i) (c2 + d2 * i))⟩ := by
  intro P mkReg
  have hPcomp : ∀ pc inst, compileTmpls tmpls 10 2 pc = some inst → P pc = inst := by
    intro pc inst hsome
    unfold compileTmpls at hsome
    split_ifs at hsome with h
    have hge : 10 ≤ pc.1 := h.1
    change singleLoopProg tmpls d2 pc = inst
    unfold singleLoopProg
    match hpc : pc.1 with
    | 0 | 2 | 3 | 4 => omega
    | 1 | _ + 5 =>
      have : compileTmpls tmpls 10 2 pc = some inst := by
        unfold compileTmpls; rw [dite_eq_left h]; exact hsome
      simp [this]
  have haux : ∀ a b v1 v2 o',
      ∃ k ≤ a * (tmpls.length * (4 * (a + v1 + v2 + d2 * a) + 5) + 3) + 1,
        (execInstr P)^[k] ⟨0, [], mkReg a b v1 v2, o'⟩ =
          ⟨4, [], mkReg (a + b) 0 (v1 + a) (v2 + d2 * a),
            o' ++ bitEncode ((List.range a).flatMap fun i => f (v1 + i) (v2 + d2 * i))⟩ := by
    intro a
    induction a with
    | zero =>
      intro b v1 v2 o'
      refine ⟨1, by omega, ?_⟩
      simp only [Function.iterate_one, execInstr, P, singleLoopProg, List.range_zero,
        List.flatMap_nil, bitEncode_eq_flatMap]
      exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
    | succ a ih =>
      intro b v1 v2 o'
      have hs0 : execInstr P ⟨0, [], mkReg (a + 1) b v1 v2, o'⟩ =
          ⟨10, [], mkReg a (b + 1) v1 v2, o'⟩ := by
        simp only [execInstr, P, singleLoopProg]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) (List.append_nil o')
      have hzero : ∀ e ∈ tmpls, ∀ i, e.uses i → (mkReg a (b + 1) v1 v2 i).2 = 0 := by
        intro e he i hi
        fin_cases i
        · exact absurd hi (huses e he)
        · rfl
        · rfl
        · rfl
      obtain ⟨kt, hkt, hrt⟩ := exec_compileTmpls P tmpls 10 2 hne hlen hPcomp [] o'
        (mkReg a (b + 1) v1 v2) hzero
      have hmap : tmpls.map (·.eval fun j => (mkReg a (b + 1) v1 v2 j).1) = f v1 v2 := by
        simpa [mkReg] using hf (fun j => (mkReg a (b + 1) v1 v2 j).1)
      rw [hmap] at hrt
      have hs2 : execInstr P ⟨2, [], mkReg a (b + 1) v1 v2, o' ++ bitEncode (f v1 v2)⟩ =
          ⟨3, [], mkReg a (b + 1) (v1 + 1) v2, o' ++ bitEncode (f v1 v2)⟩ := by
        simp only [execInstr, P, singleLoopProg]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      have hs3 : execInstr P ⟨3, [], mkReg a (b + 1) (v1 + 1) v2, o' ++ bitEncode (f v1 v2)⟩ =
          ⟨0, [], mkReg a (b + 1) (v1 + 1) (v2 + d2), o' ++ bitEncode (f v1 v2)⟩ := by
        simp only [execInstr, P, singleLoopProg]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      obtain ⟨kr, hkr, hrr⟩ := ih (b + 1) (v1 + 1) (v2 + d2) (o' ++ bitEncode (f v1 v2))
      have hinv : a + (v1 + 1) + (v2 + d2) + d2 * a = a + 1 + v1 + v2 + d2 * (a + 1) := by ring
      rw [hinv] at hkr
      have hkt' : kt ≤ tmpls.length * (4 * (a + 1 + v1 + v2 + d2 * (a + 1)) + 5) := by
        have hsum : (mkReg a (b + 1) v1 v2 0).1 + (mkReg a (b + 1) v1 v2 1).1 +
            (mkReg a (b + 1) v1 v2 2).1 + (mkReg a (b + 1) v1 v2 3).1 = a + v1 + v2 := by
          simp [mkReg]
        rw [hsum] at hkt
        have hle : 4 * (a + v1 + v2) + 5 ≤ 4 * (a + 1 + v1 + v2 + d2 * (a + 1)) + 5 := by omega
        exact hkt.trans (Nat.mul_le_mul_left _ hle)
      refine ⟨kr + (1 + (1 + (kt + 1))), ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Function.iterate_add_apply (execInstr P) kr,
          Function.iterate_add_apply (execInstr P) 1,
          Function.iterate_add_apply (execInstr P) 1,
          Function.iterate_add_apply (execInstr P) kt,
          Function.iterate_one, hs0, show (10 : Fin 128) = ⟨10, by decide⟩ from rfl, hrt,
          hs2, hs3, hrr]
        have hrange : (List.range (a + 1)).flatMap (fun i => f (v1 + i) (v2 + d2 * i)) =
            f v1 v2 ++ (List.range a).flatMap (fun i => f (v1 + 1 + i) (v2 + d2 + d2 * i)) := by
          rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simp only [Nat.add_zero, Nat.mul_zero]
          congr 1
          apply List.flatMap_congr; intro i _
          congr 1 <;> (rw [Nat.succ_eq_add_one]; ring)
        simp only [hrange, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg] <;> ring) rfl
  exact haux cnt 0 c1 c2 o

/-! ##### 3. Emitters `emitZ`, `emitV`, `emitE1` -/

private def tmplZ : List EdgeTmpl :=
  [ ⟨.z, some 1, 0, none, 0, .zm, some 1, 0, none, 0⟩,
    ⟨.z, some 1, 1, none, 0, .zm, some 1, 0, none, 0⟩ ]

private def emitZ : List Bool → List Bool :=
  runPadded (singleLoopProg tmplZ 0)
    (mkInitRegs (fun _ => []) extractR (fun _ => []) (fun _ => []) (fun _ => []))

private theorem polyEmitZ : IsPolyTime emitZ :=
  polyRunPadded _ (polyMkInitRegs (polyConst []) (polyLinGraphScan 1 3)
    (polyConst []) (polyConst []) (polyConst []))

private theorem emitZ_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitZ (encodeE n es) = bitEncode (zChainEdges (n + 3 * es.length)) := by
  set x := encodeE n es
  set R := n + 3 * es.length
  have hmk := mkInitRegs_eq (inp := fun _ => []) (r0 := extractR) (r1 := fun _ => [])
    (r2 := fun _ => []) (r3 := fun _ => []) (x := x) (a0 := R) (a1 := 0) (a2 := 0) (a3 := 0)
    (by simpa [extractR, R] using linGraphScan_encodeE 1 3 n es) rfl rfl rfl
  obtain ⟨k, hk, hrun⟩ := exec_singleLoop tmplZ 0 (by decide) (by decide)
    (by intro e he; simp only [tmplZ, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [EdgeTmpl.uses])
    (fun v1 _ => zStepEdges v1)
    (fun r => by
      simp only [tmplZ, List.map_cons, List.map_nil, EdgeTmpl.eval, Option.map_some,
        Option.map_none, Option.getD_some, Option.getD_none, zStepEdges, Nat.zero_add,
        Nat.add_comm 1])
    R 0 0 (delimit (padQuad x))
  have hbd : n ≤ x.length ∧ es.length ≤ x.length := length_encodeE_bounds n es
  have hR : R ≤ 4 * x.length := by omega
  have hsteps : k ≤ 1000 * (x.length + 1) ^ 3 := by
    have ht : tmplZ.length = 2 := rfl
    rw [ht] at hk
    have h1 : R * (2 * (4 * R + 5) + 3) + 1 ≤ 4 * x.length * (32 * x.length + 13) + 1 := by
      have := Nat.mul_le_mul hR (show 2 * (4 * R + 5) + 3 ≤ 32 * x.length + 13 by omega)
      omega
    have h2 : 4 * x.length * (32 * x.length + 13) + 1 ≤ 1000 * (x.length + 1) ^ 3 := by
      have hsq : x.length * x.length ≤ (x.length + 1) ^ 3 := by
        calc x.length * x.length ≤ (x.length + 1) * (x.length + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (x.length + 1) * (x.length + 1) * (x.length + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
          _ = (x.length + 1) ^ 3 := by ring
      have hlin : x.length ≤ (x.length + 1) ^ 3 := by
        calc x.length ≤ x.length + 1 := by omega
          _ ≤ (x.length + 1) ^ 3 := Nat.le_self_pow (by decide) _
      calc 4 * x.length * (32 * x.length + 13) + 1
          = 128 * (x.length * x.length) + 52 * x.length + 1 := by ring
        _ ≤ 128 * (x.length + 1) ^ 3 + 52 * (x.length + 1) ^ 3 + (x.length + 1) ^ 3 := by
            have h1pos : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
            omega
        _ ≤ 1000 * (x.length + 1) ^ 3 := by omega
    simp only [Nat.zero_mul, Nat.add_zero] at hk
    omega
  have hhalt : singleLoopProg tmplZ 0 4 = .halt := rfl
  unfold emitZ
  rw [runPadded_eq (singleLoopProg tmplZ 0) hmk hrun hhalt hsteps, afterFrame_delimit]
  simp [zChainEdges]

private def tmplV : List EdgeTmpl :=
  [ ⟨.z, some 1, 0, none, 0, .w, some 1, 0, none, 0⟩,
    ⟨.w, some 1, 0, none, 0, .u1, some 1, 0, none, 0⟩,
    ⟨.x 0, some 1, 0, none, 0, .u2, some 1, 0, none, 0⟩,
    ⟨.u3, some 1, 0, none, 0, .v1, some 1, 0, none, 0⟩,
    ⟨.x 1, some 1, 0, none, 0, .v2, some 1, 0, none, 0⟩,
    ⟨.x 2, some 1, 0, none, 0, .v3, some 1, 0, none, 0⟩,
    ⟨.u1, some 1, 0, none, 0, .u2, some 1, 0, none, 0⟩,
    ⟨.u2, some 1, 0, none, 0, .u3, some 1, 0, none, 0⟩,
    ⟨.u1, some 1, 0, none, 0, .u3, some 1, 0, none, 0⟩,
    ⟨.v1, some 1, 0, none, 0, .v2, some 1, 0, none, 0⟩,
    ⟨.v2, some 1, 0, none, 0, .v3, some 1, 0, none, 0⟩,
    ⟨.v1, some 1, 0, none, 0, .v3, some 1, 0, none, 0⟩ ]

private def emitV : List Bool → List Bool :=
  runPadded (singleLoopProg tmplV 0)
    (mkInitRegs (fun _ => []) extractN (fun _ => []) (fun _ => []) (fun _ => []))

private theorem polyEmitV : IsPolyTime emitV :=
  polyRunPadded _ (polyMkInitRegs (polyConst []) polyExtractN
    (polyConst []) (polyConst []) (polyConst []))

private theorem emitV_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitV (encodeE n es) = bitEncode (vtxGadgetEdges n) := by
  set x := encodeE n es
  have hmk := mkInitRegs_eq (inp := fun _ => []) (r0 := extractN) (r1 := fun _ => [])
    (r2 := fun _ => []) (r3 := fun _ => []) (x := x) (a0 := n) (a1 := 0) (a2 := 0) (a3 := 0)
    (extractN_encodeE n es) rfl rfl rfl
  obtain ⟨k, hk, hrun⟩ := exec_singleLoop tmplV 0 (by decide) (by decide)
    (by intro e he; simp only [tmplV, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [EdgeTmpl.uses])
    (fun v1 _ => vtxBlockEdges v1)
    (fun r => by
      simp only [tmplV, List.map_cons, List.map_nil, EdgeTmpl.eval, Option.map_some,
        Option.map_none, Option.getD_some, Option.getD_none, vtxBlockEdges, Nat.zero_add])
    n 0 0 (delimit (padQuad x))
  have hbd : n ≤ x.length ∧ es.length ≤ x.length := length_encodeE_bounds n es
  have hsteps : k ≤ 1000 * (x.length + 1) ^ 3 := by
    have ht : tmplV.length = 12 := rfl
    rw [ht] at hk
    simp only [Nat.zero_mul, Nat.add_zero] at hk
    have h1 : n * (12 * (4 * n + 5) + 3) + 1 ≤ x.length * (48 * x.length + 63) + 1 := by
      have := Nat.mul_le_mul hbd.1 (show 12 * (4 * n + 5) + 3 ≤ 48 * x.length + 63 by omega)
      omega
    have hsq : x.length * x.length ≤ (x.length + 1) ^ 3 := by
      calc x.length * x.length ≤ (x.length + 1) * (x.length + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (x.length + 1) * (x.length + 1) * (x.length + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = (x.length + 1) ^ 3 := by ring
    have hlin : x.length ≤ (x.length + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_self_pow (by decide) _)
    have h1pos : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : x.length * (48 * x.length + 63) + 1 =
        48 * (x.length * x.length) + 63 * x.length + 1 := by ring
    omega
  have hhalt : singleLoopProg tmplV 0 4 = .halt := rfl
  unfold emitV
  rw [runPadded_eq (singleLoopProg tmplV 0) hmk hrun hhalt hsteps, afterFrame_delimit]
  simp [vtxGadgetEdges]

private def tmplE1 : List EdgeTmpl :=
  [ ⟨.z, some 2, 0, none, 0, .ea 0, some 1, 0, none, 0⟩,
    ⟨.ea 0, some 1, 0, none, 0, .eb 0, some 1, 0, none, 0⟩,
    ⟨.eb 0, some 1, 0, none, 0, .ec 0, some 1, 0, none, 0⟩,
    ⟨.ea 0, some 1, 0, none, 0, .ec 0, some 1, 0, none, 0⟩,
    ⟨.z, some 2, 1, none, 0, .ea 1, some 1, 0, none, 0⟩,
    ⟨.ea 1, some 1, 0, none, 0, .eb 1, some 1, 0, none, 0⟩,
    ⟨.eb 1, some 1, 0, none, 0, .ec 1, some 1, 0, none, 0⟩,
    ⟨.ea 1, some 1, 0, none, 0, .ec 1, some 1, 0, none, 0⟩,
    ⟨.z, some 2, 2, none, 0, .ea 2, some 1, 0, none, 0⟩,
    ⟨.ea 2, some 1, 0, none, 0, .eb 2, some 1, 0, none, 0⟩,
    ⟨.eb 2, some 1, 0, none, 0, .ec 2, some 1, 0, none, 0⟩,
    ⟨.ea 2, some 1, 0, none, 0, .ec 2, some 1, 0, none, 0⟩ ]

private def emitE1 : List Bool → List Bool :=
  runPadded (singleLoopProg tmplE1 3)
    (mkInitRegs (fun _ => []) extractM (fun _ => []) extractN (fun _ => []))

private theorem polyEmitE1 : IsPolyTime emitE1 :=
  polyRunPadded _ (polyMkInitRegs (polyConst []) (polyLinGraphScan 0 1)
    (polyConst []) polyExtractN (polyConst []))

private theorem emitE1_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitE1 (encodeE n es) = bitEncode (edgeGad1Edges n es.length) := by
  set x := encodeE n es
  set m := es.length
  have hmk := mkInitRegs_eq (inp := fun _ => []) (r0 := extractM) (r1 := fun _ => [])
    (r2 := extractN) (r3 := fun _ => []) (x := x) (a0 := m) (a1 := 0) (a2 := n) (a3 := 0)
    (by simpa [extractM, m] using linGraphScan_encodeE 0 1 n es) rfl (extractN_encodeE n es) rfl
  obtain ⟨k, hk, hrun⟩ := exec_singleLoop tmplE1 3 (by decide) (by decide)
    (by intro e he; simp only [tmplE1, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [EdgeTmpl.uses])
    (fun t z =>
      [ (vtx .z z 0,     vtx (.ea 0) t 0), (vtx (.ea 0) t 0, vtx (.eb 0) t 0),
        (vtx (.eb 0) t 0, vtx (.ec 0) t 0), (vtx (.ea 0) t 0, vtx (.ec 0) t 0),
        (vtx .z (z + 1) 0, vtx (.ea 1) t 0), (vtx (.ea 1) t 0, vtx (.eb 1) t 0),
        (vtx (.eb 1) t 0, vtx (.ec 1) t 0), (vtx (.ea 1) t 0, vtx (.ec 1) t 0),
        (vtx .z (z + 2) 0, vtx (.ea 2) t 0), (vtx (.ea 2) t 0, vtx (.eb 2) t 0),
        (vtx (.eb 2) t 0, vtx (.ec 2) t 0), (vtx (.ea 2) t 0, vtx (.ec 2) t 0) ])
    (fun r => by
      simp only [tmplE1, List.map_cons, List.map_nil, EdgeTmpl.eval, Option.map_some,
        Option.map_none, Option.getD_some, Option.getD_none, Nat.zero_add,
        Nat.add_comm 1, Nat.add_comm 2])
    m 0 n (delimit (padQuad x))
  have hbd : n ≤ x.length ∧ m ≤ x.length := length_encodeE_bounds n es
  have hsteps : k ≤ 1000 * (x.length + 1) ^ 3 := by
    have ht : tmplE1.length = 12 := rfl
    rw [ht] at hk
    have h1 : m * (12 * (4 * (m + 0 + n + 3 * m) + 5) + 3) + 1 ≤
        x.length * (240 * x.length + 63) + 1 := by
      have := Nat.mul_le_mul hbd.2
        (show 12 * (4 * (m + 0 + n + 3 * m) + 5) + 3 ≤ 240 * x.length + 63 by omega)
      omega
    have hsq : x.length * x.length ≤ (x.length + 1) ^ 3 := by
      calc x.length * x.length ≤ (x.length + 1) * (x.length + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (x.length + 1) * (x.length + 1) * (x.length + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = (x.length + 1) ^ 3 := by ring
    have hlin : x.length ≤ (x.length + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_self_pow (by decide) _)
    have h1pos : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : x.length * (240 * x.length + 63) + 1 =
        240 * (x.length * x.length) + 63 * x.length + 1 := by ring
    omega
  have hhalt : singleLoopProg tmplE1 3 4 = .halt := rfl
  unfold emitE1
  rw [runPadded_eq (singleLoopProg tmplE1 3) hmk hrun hhalt hsteps, afterFrame_delimit]
  simp only [Nat.zero_add, edgeGad1Edges]
  rfl

/-! ##### 4. Emitter `emitX` (nested loop over `v < n`, `s < m`) -/

private def tmplX : List EdgeTmpl :=
  [ ⟨.x 0, some 1, 0, some 3, 0, .xm 0, some 1, 0, some 3, 0⟩,
    ⟨.x 0, some 1, 0, some 3, 1, .xm 0, some 1, 0, some 3, 0⟩,
    ⟨.x 1, some 1, 0, some 3, 0, .xm 1, some 1, 0, some 3, 0⟩,
    ⟨.x 1, some 1, 0, some 3, 1, .xm 1, some 1, 0, some 3, 0⟩,
    ⟨.x 2, some 1, 0, some 3, 0, .xm 2, some 1, 0, some 3, 0⟩,
    ⟨.x 2, some 1, 0, some 3, 1, .xm 2, some 1, 0, some 3, 0⟩ ]

private def progX : Fin 128 → Instr :=
  fun pc =>
    match pc.1 with
    | 0 => .drain 0 [] [] 1 5
    | 1 => .drain 2 [] [] 10 2
    | 2 => .clearReg 3 3
    | 3 => .addReg 1 1 0
    | 4 => .addReg 3 1 1
    | 5 => .halt
    | _ => (compileTmpls tmplX 10 4 pc).getD .halt

private def emitX : List Bool → List Bool :=
  runPadded progX (mkInitRegs (fun _ => []) extractN (fun _ => []) extractM (fun _ => []))

private theorem polyEmitX : IsPolyTime emitX :=
  polyRunPadded progX (polyMkInitRegs (polyConst []) polyExtractN
    (polyConst []) (polyLinGraphScan 0 1) (polyConst []))

private theorem emitX_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitX (encodeE n es) = bitEncode (xChainEdges n es.length) := by
  set x := encodeE n es
  set m := es.length
  have hmk := mkInitRegs_eq (inp := fun _ => []) (r0 := extractN) (r1 := fun _ => [])
    (r2 := extractM) (r3 := fun _ => []) (x := x) (a0 := n) (a1 := 0) (a2 := m) (a3 := 0)
    (extractN_encodeE n es) rfl (by simpa [extractM, m] using linGraphScan_encodeE 0 1 n es) rfl
  have hPcomp : ∀ pc inst, compileTmpls tmplX 10 4 pc = some inst → progX pc = inst := by
    intro pc inst hsome
    unfold compileTmpls at hsome
    split_ifs at hsome with h
    have hge : 10 ≤ pc.1 := h.1
    change progX pc = inst
    unfold progX
    match hpc : pc.1 with
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
    | _ + 6 =>
      have : compileTmpls tmplX 10 4 pc = some inst := by
        unfold compileTmpls; rw [dite_eq_left h]; exact hsome
      simp [this]
  let mkReg (a0 b0 v a2 b2 s : ℕ) : Fin 4 → ℕ × ℕ :=
    fun | 0 => (a0, b0) | 1 => (v, 0) | 2 => (a2, b2) | 3 => (s, 0)
  have hinner : ∀ a0 b0 v a2 b2 s o,
      ∃ k ≤ a2 * (6 * (4 * (a0 + v + a2 + s) + 5) + 2) + 1,
        (execInstr progX)^[k] ⟨1, [], mkReg a0 b0 v a2 b2 s, o⟩ =
          ⟨2, [], mkReg a0 b0 v (a2 + b2) 0 (s + a2),
            o ++ bitEncode ((List.range a2).flatMap fun i => xStepEdges v (s + i))⟩ := by
    intro a0 b0 v a2
    induction a2 with
    | zero =>
      intro b2 s o
      refine ⟨1, by omega, ?_⟩
      simp only [Function.iterate_one, execInstr, progX, List.range_zero,
        List.flatMap_nil, bitEncode_eq_flatMap]
      exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
    | succ a2 ih =>
      intro b2 s o
      have hs1 : execInstr progX ⟨1, [], mkReg a0 b0 v (a2 + 1) b2 s, o⟩ =
          ⟨10, [], mkReg a0 b0 v a2 (b2 + 1) s, o⟩ := by
        simp only [execInstr, progX]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) (List.append_nil o)
      have hzero : ∀ e ∈ tmplX, ∀ i, e.uses i → (mkReg a0 b0 v a2 (b2 + 1) s i).2 = 0 := by
        intro e he i hi
        simp only [tmplX, List.mem_cons, List.not_mem_nil, or_false] at he
        fin_cases i
        · rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [EdgeTmpl.uses] at hi
        · rfl
        · rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [EdgeTmpl.uses] at hi
        · rfl
      obtain ⟨kt, hkt, hrt⟩ := exec_compileTmpls progX tmplX 10 4 (by decide) (by decide) hPcomp
        [] o (mkReg a0 b0 v a2 (b2 + 1) s) hzero
      have hmap : tmplX.map (·.eval fun j => (mkReg a0 b0 v a2 (b2 + 1) s j).1) =
          xStepEdges v s := by
        simp only [tmplX, List.map_cons, List.map_nil, EdgeTmpl.eval, Option.map_some,
          Option.getD_some, mkReg, xStepEdges, Nat.zero_add, Nat.add_comm 1]
      rw [hmap] at hrt
      have hs4 : execInstr progX
          ⟨4, [], mkReg a0 b0 v a2 (b2 + 1) s, o ++ bitEncode (xStepEdges v s)⟩ =
          ⟨1, [], mkReg a0 b0 v a2 (b2 + 1) (s + 1), o ++ bitEncode (xStepEdges v s)⟩ := by
        simp only [execInstr, progX]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      obtain ⟨kr, hkr, hrr⟩ := ih (b2 + 1) (s + 1) (o ++ bitEncode (xStepEdges v s))
      have hinv : a0 + v + a2 + (s + 1) = a0 + v + (a2 + 1) + s := by omega
      rw [hinv] at hkr
      have hkt' : kt ≤ 6 * (4 * (a0 + v + (a2 + 1) + s) + 5) := by
        have ht : tmplX.length = 6 := rfl
        rw [ht] at hkt
        have hsum : (mkReg a0 b0 v a2 (b2 + 1) s 0).1 + (mkReg a0 b0 v a2 (b2 + 1) s 1).1 +
            (mkReg a0 b0 v a2 (b2 + 1) s 2).1 + (mkReg a0 b0 v a2 (b2 + 1) s 3).1 =
            a0 + v + a2 + s := by simp [mkReg]
        rw [hsum] at hkt
        omega
      refine ⟨kr + (1 + (kt + 1)), ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Function.iterate_add_apply (execInstr progX) kr,
          Function.iterate_add_apply (execInstr progX) 1,
          Function.iterate_add_apply (execInstr progX) kt,
          Function.iterate_one, hs1, show (10 : Fin 128) = ⟨10, by decide⟩ from rfl, hrt,
          hs4, hrr]
        have hrange : (List.range (a2 + 1)).flatMap (fun i => xStepEdges v (s + i)) =
            xStepEdges v s ++ (List.range a2).flatMap (fun i => xStepEdges v (s + 1 + i)) := by
          rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simp only [Nat.add_zero]
          congr 1
          apply List.flatMap_congr; intro i _
          congr 1; omega
        simp only [hrange, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg] <;> omega) rfl
  have houter : ∀ a0 b0 v o,
      ∃ k ≤ a0 * (m * (6 * (4 * (a0 + v + m) + 5) + 2) + 4) + 1,
        (execInstr progX)^[k] ⟨0, [], mkReg a0 b0 v m 0 0, o⟩ =
          ⟨5, [], mkReg (a0 + b0) 0 (v + a0) m 0 0,
            o ++ bitEncode ((List.range a0).flatMap fun i =>
              (List.range m).flatMap fun s => xStepEdges (v + i) s)⟩ := by
    intro a0
    induction a0 with
    | zero =>
      intro b0 v o
      refine ⟨1, by omega, ?_⟩
      simp only [Function.iterate_one, execInstr, progX, List.range_zero,
        List.flatMap_nil, bitEncode_eq_flatMap]
      exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
    | succ a0 ih =>
      intro b0 v o
      have hs0 : execInstr progX ⟨0, [], mkReg (a0 + 1) b0 v m 0 0, o⟩ =
          ⟨1, [], mkReg a0 (b0 + 1) v m 0 0, o⟩ := by
        simp only [execInstr, progX]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) (List.append_nil o)
      obtain ⟨ki, hki, hri⟩ := hinner a0 (b0 + 1) v m 0 0 o
      simp only [Nat.add_zero, Nat.zero_add] at hri hki
      set block := (List.range m).flatMap fun s => xStepEdges v s
      have hs2 : execInstr progX ⟨2, [], mkReg a0 (b0 + 1) v m 0 m, o ++ bitEncode block⟩ =
          ⟨3, [], mkReg a0 (b0 + 1) v m 0 0, o ++ bitEncode block⟩ := by
        simp only [execInstr, progX]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      have hs3 : execInstr progX ⟨3, [], mkReg a0 (b0 + 1) v m 0 0, o ++ bitEncode block⟩ =
          ⟨0, [], mkReg a0 (b0 + 1) (v + 1) m 0 0, o ++ bitEncode block⟩ := by
        simp only [execInstr, progX]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      obtain ⟨kr, hkr, hrr⟩ := ih (b0 + 1) (v + 1) (o ++ bitEncode block)
      have hinv : a0 + (v + 1) + m = a0 + 1 + v + m := by omega
      rw [hinv] at hkr
      have hki' : ki ≤ m * (6 * (4 * (a0 + 1 + v + m) + 5) + 2) + 1 := by
        have hle : 6 * (4 * (a0 + v + m) + 5) + 2 ≤ 6 * (4 * (a0 + 1 + v + m) + 5) + 2 := by omega
        have := Nat.mul_le_mul_left m hle
        omega
      refine ⟨kr + (1 + (1 + (ki + 1))), ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Function.iterate_add_apply (execInstr progX) kr,
          Function.iterate_add_apply (execInstr progX) 1,
          Function.iterate_add_apply (execInstr progX) 1,
          Function.iterate_add_apply (execInstr progX) ki,
          Function.iterate_one, hs0, hri, hs2, hs3, hrr]
        have hrange : (List.range (a0 + 1)).flatMap (fun i =>
            (List.range m).flatMap fun s => xStepEdges (v + i) s) =
            block ++ (List.range a0).flatMap (fun i =>
              (List.range m).flatMap fun s => xStepEdges (v + 1 + i) s) := by
          rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simp only [Nat.add_zero]
          congr 1
          apply List.flatMap_congr; intro i _
          apply List.flatMap_congr; intro s _
          rw [show v + (i + 1) = v + 1 + i by omega]
        simp only [hrange, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg] <;> omega) rfl
  obtain ⟨k, hk, hrun⟩ := houter n 0 0 (delimit (padQuad x))
  have hreg0 : (fun | 0 => (n, 0) | 1 => (0, 0) | 2 => (m, 0) | 3 => (0, 0) : Fin 4 → ℕ × ℕ) =
      mkReg n 0 0 m 0 0 := by funext j; fin_cases j <;> rfl
  rw [hreg0] at hmk
  have hbd : n ≤ x.length ∧ m ≤ x.length := length_encodeE_bounds n es
  have hsteps : k ≤ 1000 * (x.length + 1) ^ 3 := by
    have h1 : m * (6 * (4 * (n + 0 + m) + 5) + 2) + 4 ≤ x.length * (48 * x.length + 32) + 4 := by
      have := Nat.mul_le_mul hbd.2
        (show 6 * (4 * (n + 0 + m) + 5) + 2 ≤ 48 * x.length + 32 by omega)
      omega
    have h2 : n * (m * (6 * (4 * (n + 0 + m) + 5) + 2) + 4) ≤
        x.length * (x.length * (48 * x.length + 32) + 4) := Nat.mul_le_mul hbd.1 h1
    have hcub : x.length * (x.length * (48 * x.length + 32) + 4) + 1 ≤
        1000 * (x.length + 1) ^ 3 := by
      have h3 : x.length * (x.length * x.length) ≤ (x.length + 1) ^ 3 := by
        have := Nat.pow_le_pow_left (show x.length ≤ x.length + 1 by omega) 3
        calc x.length * (x.length * x.length) = x.length ^ 3 := by ring
          _ ≤ (x.length + 1) ^ 3 := this
      have h2' : x.length * x.length ≤ (x.length + 1) ^ 3 := by
        calc x.length * x.length ≤ (x.length + 1) * (x.length + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (x.length + 1) * (x.length + 1) * (x.length + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
          _ = (x.length + 1) ^ 3 := by ring
      have h1' : x.length ≤ (x.length + 1) ^ 3 :=
        le_trans (by omega) (Nat.le_self_pow (by decide) _)
      have h0' : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have heq : x.length * (x.length * (48 * x.length + 32) + 4) + 1 =
          48 * (x.length * (x.length * x.length)) + 32 * (x.length * x.length) +
            4 * x.length + 1 := by ring
      omega
    omega
  have hhalt : progX 5 = .halt := rfl
  unfold emitX
  rw [runPadded_eq progX hmk hrun hhalt hsteps, afterFrame_delimit]
  simp [xChainEdges]

/-! ##### 5. Emitter `emitE2` (streaming over `edgeBits es`) -/

private def tmplE2 : List EdgeTmpl :=
  [ ⟨.x 0, some 1, 0, some 0, 1, .eb 0, some 0, 0, none, 0⟩,
    ⟨.x 0, some 2, 0, some 0, 1, .ec 0, some 0, 0, none, 0⟩,
    ⟨.x 1, some 1, 0, some 0, 1, .eb 1, some 0, 0, none, 0⟩,
    ⟨.x 1, some 2, 0, some 0, 1, .ec 1, some 0, 0, none, 0⟩,
    ⟨.x 2, some 1, 0, some 0, 1, .eb 2, some 0, 0, none, 0⟩,
    ⟨.x 2, some 2, 0, some 0, 1, .ec 2, some 0, 0, none, 0⟩ ]

private def progE2 : Fin 128 → Instr :=
  fun pc =>
    match pc.1 with
    | 0 => .readUnary 1 1 7
    | 1 => .readUnary 2 10 7
    | 4 => .clearReg 1 5
    | 5 => .clearReg 2 6
    | 6 => .addReg 0 1 0
    | 7 => .halt
    | _ => (compileTmpls tmplE2 10 4 pc).getD .halt

private def emitE2 : List Bool → List Bool :=
  runPadded progE2
    (mkInitRegs extractEdgeBits (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => []))

private theorem polyEmitE2 : IsPolyTime emitE2 :=
  polyRunPadded progE2 (polyMkInitRegs polyExtractEdgeBits (polyConst [])
    (polyConst []) (polyConst []) (polyConst []))

private theorem emitE2_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitE2 (encodeE n es) = bitEncode (edgeGad2Edges es) := by
  set x := encodeE n es
  have hmk := mkInitRegs_eq (inp := extractEdgeBits) (r0 := fun _ => []) (r1 := fun _ => [])
    (r2 := fun _ => []) (r3 := fun _ => []) (x := x) (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0)
    rfl rfl rfl rfl
  have hPcomp : ∀ pc inst, compileTmpls tmplE2 10 4 pc = some inst → progE2 pc = inst := by
    intro pc inst hsome
    unfold compileTmpls at hsome
    split_ifs at hsome with h
    have hge : 10 ≤ pc.1 := h.1
    change progE2 pc = inst
    unfold progE2
    match hpc : pc.1 with
    | 0 | 1 | 4 | 5 | 6 | 7 => omega
    | 2 | 3 | _ + 8 =>
      have : compileTmpls tmplE2 10 4 pc = some inst := by
        unfold compileTmpls; rw [dite_eq_left h]; exact hsome
      simp [this]
  let mkReg (t u v : ℕ) : Fin 4 → ℕ × ℕ :=
    fun | 0 => (t, 0) | 1 => (u, 0) | 2 => (v, 0) | 3 => (0, 0)
  have hread1 : ∀ u rest t v o,
      (execInstr progE2)^[u + 1] ⟨0, List.replicate u true ++ false :: rest, mkReg t 0 v, o⟩ =
        ⟨1, rest, mkReg t u v, o⟩ := by
    intro u rest t v o
    have haux : ∀ a c,
        (execInstr progE2)^[a + 1] ⟨0, List.replicate a true ++ false :: rest, mkReg t c v, o⟩ =
          ⟨1, rest, mkReg t (c + a) v, o⟩ := by
      intro a
      induction a with
      | zero => intro c; simp [execInstr, progE2]
      | succ a ih =>
        intro c
        rw [Function.iterate_succ_apply]
        have hs : execInstr progE2
            ⟨0, List.replicate (a + 1) true ++ false :: rest, mkReg t c v, o⟩ =
            ⟨0, List.replicate a true ++ false :: rest, mkReg t (c + 1) v, o⟩ := by
          simp only [List.replicate_succ, List.cons_append, execInstr, progE2]
          exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
        rw [hs, ih (c + 1)]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]; omega) rfl
    simpa using haux u 0
  have hread2 : ∀ v rest t u o,
      (execInstr progE2)^[v + 1] ⟨1, List.replicate v true ++ false :: rest, mkReg t u 0, o⟩ =
        ⟨10, rest, mkReg t u v, o⟩ := by
    intro v rest t u o
    have haux : ∀ a c,
        (execInstr progE2)^[a + 1] ⟨1, List.replicate a true ++ false :: rest, mkReg t u c, o⟩ =
          ⟨10, rest, mkReg t u (c + a), o⟩ := by
      intro a
      induction a with
      | zero => intro c; simp [execInstr, progE2]
      | succ a ih =>
        intro c
        rw [Function.iterate_succ_apply]
        have hs : execInstr progE2
            ⟨1, List.replicate (a + 1) true ++ false :: rest, mkReg t u c, o⟩ =
            ⟨1, List.replicate a true ++ false :: rest, mkReg t u (c + 1), o⟩ := by
          simp only [List.replicate_succ, List.cons_append, execInstr, progE2]
          exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
        rw [hs, ih (c + 1)]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]; omega) rfl
    simpa using haux v 0
  have hloop : ∀ l t o,
      ∃ k ≤ (edgeBits l).length * (24 * (t + (edgeBits l).length) + 34) + 1,
        (execInstr progE2)^[k] ⟨0, edgeBits l, mkReg t 0 0, o⟩ =
          ⟨7, [], mkReg (t + l.length) 0 0, o ++ bitEncode (edgeGad2Aux t l)⟩ := by
    intro l
    induction l with
    | nil =>
      intro t o
      refine ⟨1, by omega, ?_⟩
      simp [execInstr, progE2, edgeBits, edgeGad2Aux, bitEncode_eq_flatMap]
    | cons e l ih =>
      intro t o
      rcases e with ⟨u, v⟩
      have heb : edgeBits ((u, v) :: l) =
          List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits l) := by
        simp [edgeBits, List.append_assoc]
      rw [heb]
      have hr1 := hread1 u (List.replicate v true ++ false :: edgeBits l) t 0 o
      have hr2 := hread2 v (edgeBits l) t u o
      obtain ⟨kt, hkt, hrt⟩ := exec_compileTmpls progE2 tmplE2 10 4 (by decide) (by decide) hPcomp
        (edgeBits l) o (mkReg t u v) (by intro _ _ i _; fin_cases i <;> rfl)
      have hmap : tmplE2.map (·.eval fun j => (mkReg t u v j).1) = edgeGad2Block t u v := by
        simp only [tmplE2, List.map_cons, List.map_nil, EdgeTmpl.eval, Option.map_some,
          Option.map_none, Option.getD_some, Option.getD_none, mkReg, edgeGad2Block, Nat.zero_add,
          Nat.add_comm 1]
      rw [hmap] at hrt
      have hs4 : execInstr progE2
          ⟨4, edgeBits l, mkReg t u v, o ++ bitEncode (edgeGad2Block t u v)⟩ =
          ⟨5, edgeBits l, mkReg t 0 v, o ++ bitEncode (edgeGad2Block t u v)⟩ := by
        simp only [execInstr, progE2]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      have hs5 : execInstr progE2
          ⟨5, edgeBits l, mkReg t 0 v, o ++ bitEncode (edgeGad2Block t u v)⟩ =
          ⟨6, edgeBits l, mkReg t 0 0, o ++ bitEncode (edgeGad2Block t u v)⟩ := by
        simp only [execInstr, progE2]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      have hs6 : execInstr progE2
          ⟨6, edgeBits l, mkReg t 0 0, o ++ bitEncode (edgeGad2Block t u v)⟩ =
          ⟨0, edgeBits l, mkReg (t + 1) 0 0, o ++ bitEncode (edgeGad2Block t u v)⟩ := by
        simp only [execInstr, progE2]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]) rfl
      obtain ⟨kr, hkr, hrr⟩ := ih (t + 1) (o ++ bitEncode (edgeGad2Block t u v))
      have hlen : (edgeBits ((u, v) :: l)).length = u + v + 2 + (edgeBits l).length := by
        rw [heb]; simp [List.length_append, List.length_replicate]; omega
      have hkr' : kr ≤ (edgeBits l).length *
          (24 * (t + (edgeBits ((u, v) :: l)).length) + 34) + 1 := by
        have hle : 24 * (t + 1 + (edgeBits l).length) + 34 ≤
            24 * (t + (edgeBits ((u, v) :: l)).length) + 34 := by omega
        have := Nat.mul_le_mul_left (edgeBits l).length hle
        omega
      have hkt' : kt ≤ 24 * (t + u + v) + 30 := by
        have ht : tmplE2.length = 6 := rfl
        rw [ht] at hkt
        have hsum : (mkReg t u v 0).1 + (mkReg t u v 1).1 + (mkReg t u v 2).1 +
            (mkReg t u v 3).1 = t + u + v := by simp [mkReg]
        rw [hsum] at hkt
        omega
      have hstep_bd : (u + 1) + (v + 1) + kt + 3 ≤
          (u + v + 2) * (24 * (t + (edgeBits ((u, v) :: l)).length) + 34) := by
        have h1 : (u + 1) + (v + 1) + kt + 3 ≤ 24 * (t + (edgeBits ((u, v) :: l)).length) + 34 +
            (u + v + 2) := by omega
        have h2 : 2 ≤ u + v + 2 := by omega
        have h3 : (u + v + 2) + (24 * (t + (edgeBits ((u, v) :: l)).length) + 34) ≤
            (u + v + 2) * (24 * (t + (edgeBits ((u, v) :: l)).length) + 34) := by
          have ha : 2 ≤ 24 * (t + (edgeBits ((u, v) :: l)).length) + 34 := by omega
          nlinarith
        omega
      let sv := v + 1
      let su := u + 1
      refine ⟨kr + (1 + (1 + (1 + (kt + (sv + su))))), ?_, ?_⟩
      · rw [← heb, hlen, Nat.add_mul]
        rw [hlen] at hkr' hstep_bd
        omega
      · rw [Function.iterate_add_apply (execInstr progE2) kr,
          Function.iterate_add_apply (execInstr progE2) 1,
          Function.iterate_add_apply (execInstr progE2) 1,
          Function.iterate_add_apply (execInstr progE2) 1,
          Function.iterate_add_apply (execInstr progE2) kt,
          Function.iterate_add_apply (execInstr progE2) sv,
          Function.iterate_one, hr1, hr2, show (10 : Fin 128) = ⟨10, by decide⟩ from rfl, hrt,
          hs4, hs5, hs6, hrr]
        simp only [edgeGad2Aux, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc,
          List.length_cons]
        exact regState_eq rfl rfl (fun j => by fin_cases j <;> simp [mkReg]; omega) rfl
  obtain ⟨k, hk, hrun⟩ := hloop es 0 (delimit (padQuad x))
  rw [extractEdgeBits_encodeE] at hmk
  have hreg0 : (fun | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (0, 0) : Fin 4 → ℕ × ℕ) =
      mkReg 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [hreg0] at hmk
  have hle_eb : (edgeBits es).length ≤ x.length := by
    simp only [x, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hsteps : k ≤ 1000 * (x.length + 1) ^ 3 := by
    have h1 : (edgeBits es).length * (24 * (0 + (edgeBits es).length) + 34) ≤
        x.length * (24 * x.length + 34) :=
      Nat.mul_le_mul hle_eb (by omega)
    have hsq : x.length * x.length ≤ (x.length + 1) ^ 3 := by
      calc x.length * x.length ≤ (x.length + 1) * (x.length + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (x.length + 1) * (x.length + 1) * (x.length + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = (x.length + 1) ^ 3 := by ring
    have hlin : x.length ≤ (x.length + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_self_pow (by decide) _)
    have h1pos : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : x.length * (24 * x.length + 34) + 1 =
        24 * (x.length * x.length) + 34 * x.length + 1 := by ring
    omega
  have hhalt : progE2 7 = .halt := rfl
  unfold emitE2
  rw [runPadded_eq progE2 hmk hrun hhalt hsteps, afterFrame_delimit]
  rfl

/-! #### Full reduction `convF` and main NP-hardness theorem -/

private def convF (x : List Bool) : List Bool :=
  delimit (emitN x) ++
    (delimit (emitZ x ++ emitX x ++ emitV x ++ emitE1 x ++ emitE2 x) ++ emitK x)

private theorem polyCombine {fN fZ fX fV fE1 fE2 fK : List Bool → List Bool}
    (hN : IsPolyTime fN) (hZ : IsPolyTime fZ) (hX : IsPolyTime fX) (hV : IsPolyTime fV)
    (hE1 : IsPolyTime fE1) (hE2 : IsPolyTime fE2) (hK : IsPolyTime fK) :
    IsPolyTime fun x =>
      delimit (fN x) ++ (delimit (fZ x ++ fX x ++ fV x ++ fE1 x ++ fE2 x) ++ fK x) := by
  have h1 : IsPolyTime fun x => delimit (fN x) := hN.comp polyDelimit
  have h2 : IsPolyTime fun x => fZ x ++ fX x := polyAppend hZ hX
  have h3 : IsPolyTime fun x => fZ x ++ fX x ++ fV x := polyAppend h2 hV
  have h4 : IsPolyTime fun x => fZ x ++ fX x ++ fV x ++ fE1 x := polyAppend h3 hE1
  have h5 : IsPolyTime fun x => fZ x ++ fX x ++ fV x ++ fE1 x ++ fE2 x := polyAppend h4 hE2
  have h6 : IsPolyTime fun x => delimit (fZ x ++ fX x ++ fV x ++ fE1 x ++ fE2 x) :=
    h5.comp polyDelimit
  have h7 : IsPolyTime fun x => delimit (fZ x ++ fX x ++ fV x ++ fE1 x ++ fE2 x) ++ fK x :=
    polyAppend h6 hK
  exact polyAppend h1 h7

private theorem polyConvF : IsPolyTime convF :=
  polyCombine polyEmitN polyEmitZ polyEmitX polyEmitV polyEmitE1 polyEmitE2 polyEmitK

private theorem convF_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convF (encodeE n es) = bitEncode (targetInstance n es) := by
  unfold convF targetInstance targetEdges
  rw [emitN_encodeE, emitZ_encodeE, emitX_encodeE, emitV_encodeE, emitE1_encodeE,
    emitE2_encodeE, emitK_encodeE]
  change delimit (bitEncode (targetN n es.length)) ++
      (delimit (bitEncode (zChainEdges (n + 3 * es.length)) ++
        bitEncode (xChainEdges n es.length) ++ bitEncode (vtxGadgetEdges n) ++
        bitEncode (edgeGad1Edges n es.length) ++ bitEncode (edgeGad2Edges es)) ++
        bitEncode (targetK n es.length)) =
    delimit (bitEncode (targetN n es.length)) ++
      (delimit (bitEncode (zChainEdges (n + 3 * es.length) ++ xChainEdges n es.length ++
        vtxGadgetEdges n ++ edgeGad1Edges n es.length ++ edgeGad2Edges es)) ++
        bitEncode (targetK n es.length))
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

end PolyTime

end Helpers

/-- **SAT reduces to SIMPLE MAX CUT on graphs of maximum degree 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND16], comment; Yannakakis
(1978). -/
public theorem satDec_polyManyOneRed_simpleMaxCutDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutDegreeThreeDec := by
  refine ⟨convF ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyConvF, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [Cslib.Complexity.Karp.noCol, convF_encodeE]
    exact Internal.target_correct (by decide) (by decide)
  | some φ =>
    simp only [Cslib.Complexity.Karp.toCol, convF_encodeE]
    have hg := Cslib.Complexity.Karp.colGood_colSt φ
    exact Internal.target_correct (by have := hg.three_le; omega)
      (fun e he => hg.em_lt e (List.mem_reverse.1 he))

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
