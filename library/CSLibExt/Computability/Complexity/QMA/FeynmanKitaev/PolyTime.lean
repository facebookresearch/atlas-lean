/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PolyTimeEnc
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# The Pauli form of the Feynman–Kitaev Hamiltonian is computable in polynomial time

The encoded Pauli expansion of the Feynman–Kitaev Hamiltonian
(`Cslib.Complexity.Classes.QMA.FeynmanKitaev.PolyTime.fkPauliTermsEnc`) decodes to the list of
weighted Pauli strings of the Hamiltonian (`decodeHam_fkPauliTermsEnc`). This file proves that
it is computable in polynomial time.

* `polyRaw_fkPauliTermsEnc`: if the input bits, the witness size, the ancilla count and the gate
  list are computed in polynomial time from some data, and the ancilla count is bounded by a
  polynomial in the length of the encoding of the data, then the encoded Pauli expansion is
  computed in polynomial time from the data, on encodings. This is the form used to compose the
  construction with other polynomial-time maps.
* `isPolyTime_fkPauliTermsEnc`: the encoded Pauli expansion is polynomial-time computable from the
  input bits, the witness size in binary, the ancilla count in unary (as the length of a list of
  bits) and the gate list.
* `length_fkPauliTermsEnc_le`: the length of the encoding of the output is bounded by a
  polynomial in the length of the encoding of the input.

Some bound on the ancilla count is needed: the expansion has at least one term per ancilla
qubit, so with the ancilla count written in binary the output is exponentially longer than the
input. The witness size only enters the qubit addresses and may be written in binary. The number
of clock qubits is the number of gates.

The proof writes every step with the closure properties of raw polynomial-time maps: per-label
coefficients are sums over constant lists of bit vectors, label strings are flat maps over
constant lists of positions, every operator entry is built from gate entries by a constant number
of operations on encoded rationals, and the terms run over the input with positions, bounded
ranges and the gates with positions. The propagation terms are split into the four shapes of
their clock window (whether $t \ge 2$ and whether $t < T$), each with constant window patterns.

## References

* A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, American
  Mathematical Society, 2002, Section 14.4.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev.PolyTime

set_option autoImplicit false

open scoped Matrix BigOperators
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
open Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime (StringEnc PauliHamEnc)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatEncArith
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd
  (pcomp raw_natEqZero add2 sub2 mul2 le2 lt2 ite_dec raw_getD)

/-! ### Encoded rationals -/

section RatOps

variable {α : Type} [BitstringEncoding α]

private theorem gaussMul2 {f g : α → RatEnc × RatEnc} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => gaussMul (f a) (g a)) :=
  PolyRaw.pair
    (ratSub2 (ratMul2 (pcomp hf PolyRaw.fst) (pcomp hg PolyRaw.fst))
      (ratMul2 (pcomp hf PolyRaw.snd) (pcomp hg PolyRaw.snd)))
    (ratAdd2 (ratMul2 (pcomp hf PolyRaw.fst) (pcomp hg PolyRaw.snd))
      (ratMul2 (pcomp hf PolyRaw.snd) (pcomp hg PolyRaw.fst)))

private theorem raw_scaleEnc (k : ℕ) {f : α → RatEnc} (hf : PolyRaw f) :
    PolyRaw (fun a => scaleEnc k (f a)) :=
  PolyRaw.pair (pcomp hf PolyRaw.fst) (PolyRaw.pair (pcomp hf (pcomp PolyRaw.snd PolyRaw.fst))
    (mul2 (pcomp hf (pcomp PolyRaw.snd PolyRaw.snd)) (PolyRaw.const (2 ^ k))))

private theorem raw_phaseEnc (w : ℕ) {f : α → RatEnc × RatEnc} (hf : PolyRaw f) :
    PolyRaw (fun a => phaseEnc w (f a)) := by
  by_cases h0 : w % 4 = 0
  · exact (pcomp hf PolyRaw.fst).congr fun a => by rw [phaseEnc, ite_eq_left h0]
  by_cases h1 : w % 4 = 1
  · exact (ratNeg1 (pcomp hf PolyRaw.snd)).congr fun a => by
      rw [phaseEnc, ite_eq_right h0, ite_eq_left h1]
  by_cases h2 : w % 4 = 2
  · exact (ratNeg1 (pcomp hf PolyRaw.fst)).congr fun a => by
      rw [phaseEnc, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
  · exact (pcomp hf PolyRaw.snd).congr fun a => by
      rw [phaseEnc, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

private theorem raw_signEnc (n : ℕ) {f : α → RatEnc} (hf : PolyRaw f) :
    PolyRaw (fun a => signEnc n (f a)) := by
  by_cases h : n % 2 = 1
  · exact (ratNeg1 hf).congr fun a => by simp only [signEnc, h, ↓reduceIte]
  · exact hf.congr fun a => by simp only [signEnc, h, ↓reduceIte]

end RatOps

/-! ### Constant lists -/

section Const

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- A flat map over a constant list, of maps that are raw polynomial-time for each element.
private theorem flatMapConst {δ : Type} (L : List δ) {F : α → δ → List β}
    (h : ∀ d ∈ L, PolyRaw (fun a => F a d)) : PolyRaw (fun a => L.flatMap (F a)) := by
  induction L with
  | nil => exact (PolyRaw.nil (α := α) (β := β)).congr fun _ => rfl
  | cons d L ih =>
    exact (PolyRaw.append (h d (by simp)) (ih fun e he => h e (by simp [he]))).congr
      fun _ => (List.flatMap_cons ..).symm

-- A sum over a constant list, of maps that are raw polynomial-time for each element.
private theorem sumConst {δ : Type} (L : List δ) {F : α → δ → RatEnc}
    (h : ∀ d ∈ L, PolyRaw (fun a => F a d)) : PolyRaw (fun a => sumEnc (L.map (F a))) := by
  induction L with
  | nil => exact (PolyRaw.const (α := α) zeroEnc).congr fun _ => rfl
  | cons d L ih =>
    exact (ratAdd2 (h d (by simp)) (ih fun e he => h e (by simp [he]))).congr fun _ => rfl

end Const

/-! ### Encoded operators -/

section Ops

variable {α : Type} [BitstringEncoding α]

-- Every entry of an encoded operator is raw polynomial-time.
private def EntPoly {k : ℕ} (E : α → GaussEnc k) : Prop := ∀ y z, PolyRaw (fun a => E a y z)

private theorem EntPoly.const {k : ℕ} (E : GaussEnc k) : EntPoly (fun _ : α => E) :=
  fun _ _ => PolyRaw.const _

private theorem EntPoly.kron {k l : ℕ} {E : α → GaussEnc k} {F : α → GaussEnc l}
    (hE : EntPoly E) (hF : EntPoly F) : EntPoly (fun a => kronE (E a) (F a)) :=
  fun _ _ => (gaussMul2 (hE _ _) (hF _ _)).congr fun _ => rfl

private theorem EntPoly.add {k : ℕ} {E F : α → GaussEnc k} (hE : EntPoly E) (hF : EntPoly F) :
    EntPoly (fun a => addE (E a) (F a)) := fun y z =>
  (PolyRaw.pair (ratAdd2 (pcomp (hE y z) PolyRaw.fst) (pcomp (hF y z) PolyRaw.fst))
    (ratAdd2 (pcomp (hE y z) PolyRaw.snd) (pcomp (hF y z) PolyRaw.snd))).congr fun _ => rfl

private theorem EntPoly.sub {k : ℕ} {E F : α → GaussEnc k} (hE : EntPoly E) (hF : EntPoly F) :
    EntPoly (fun a => subE (E a) (F a)) := fun y z =>
  (PolyRaw.pair (ratSub2 (pcomp (hE y z) PolyRaw.fst) (pcomp (hF y z) PolyRaw.fst))
    (ratSub2 (pcomp (hE y z) PolyRaw.snd) (pcomp (hF y z) PolyRaw.snd))).congr fun _ => rfl

private theorem EntPoly.smul {k : ℕ} (c : RatEnc) {E : α → GaussEnc k} (hE : EntPoly E) :
    EntPoly (fun a => smulE c (E a)) := fun y z =>
  (PolyRaw.pair (ratMul2 (PolyRaw.const c) (pcomp (hE y z) PolyRaw.fst))
    (ratMul2 (PolyRaw.const c) (pcomp (hE y z) PolyRaw.snd))).congr fun _ => rfl

private theorem EntPoly.conjT {k : ℕ} {E : α → GaussEnc k} (hE : EntPoly E) :
    EntPoly (fun a => conjTE (E a)) := fun y z =>
  (PolyRaw.pair (pcomp (hE z y) PolyRaw.fst) (ratNeg1 (pcomp (hE z y) PolyRaw.snd))).congr
    fun _ => rfl

private theorem entPoly_gateE {g : α → QGate} (hg : PolyRaw g) :
    EntPoly (fun a => gateE (g a)) := fun y z =>
  (pcomp (PolyRaw.pair (pcomp hg (pcomp PolyRaw.snd PolyRaw.snd))
    (PolyRaw.const (qIdx2 (bitPairEquiv y) * 4 + qIdx2 (bitPairEquiv z))))
    (raw_getD ((false, 0, 1), (false, 0, 1)))).congr fun _ => rfl

private theorem entPoly_transitionE {l : ℕ} {U : α → GaussEnc 2} (hU : EntPoly U)
    (p p' : Fin l → ZMod 2) : EntPoly (fun a => transitionE (U a) p p') :=
  EntPoly.smul halfC (EntPoly.sub (EntPoly.sub (EntPoly.kron (EntPoly.const _) (EntPoly.const _))
    (EntPoly.kron hU (EntPoly.const _))) (EntPoly.kron (EntPoly.conjT hU) (EntPoly.const _)))

private theorem entPoly_inputE {b : α → Bool} (hb : PolyRaw b) :
    EntPoly (fun a => inputE (b a)) := fun y z =>
  (PolyRaw.ite hb (PolyRaw.const (inputE true y z)) (PolyRaw.const (inputE false y z))).congr
    fun a => by dsimp only; cases b a <;> simp

private theorem raw_localCoeffEnc {k : ℕ} {E : α → GaussEnc k} (hE : EntPoly E)
    (a b : Fin k → ZMod 2) : PolyRaw (fun x => localCoeffEnc (E x) a b) :=
  (raw_scaleEnc k (sumConst (bitVecs k) (F := fun x y => signEnc (b ⬝ᵥ y).val
    (phaseEnc (∑ i, (a i).val * (b i).val) (E x y (y + a))))
    fun y _ => raw_signEnc _ (raw_phaseEnc _ (hE y (y + a))))).congr fun _ => rfl

private theorem raw_labelStringEnc {k : ℕ} {L : α → List ℕ} (hL : PolyRaw L)
    (a b : Fin k → ZMod 2) : PolyRaw (fun x => labelStringEnc (L x) a b) :=
  (flatMapConst (List.finRange k) (F := fun x i => letterEnc (L x) a b i) fun i _ => by
    by_cases h : a i = 0 ∧ b i = 0
    · exact (PolyRaw.nil (α := α) (β := ℕ × Bool × Bool)).congr fun x => by
        rw [letterEnc, ite_eq_left h]
    · exact (PolyRaw.singleton (PolyRaw.pair (pcomp (PolyRaw.pair hL (PolyRaw.const i.val))
        (raw_getD 0)) (PolyRaw.const (decide (a i = 1), decide (b i = 1))))).congr fun x => by
          rw [letterEnc, ite_eq_right h]).congr fun _ => rfl

private theorem raw_termRow {c : α → RatEnc} {s : α → StringEnc} (hc : PolyRaw c)
    (hs : PolyRaw s) : PolyRaw (fun x => termRow (c x) (s x)) :=
  (ite_dec (P := fun x => (c x).2.1 = 0)
    (pcomp (pcomp hc (pcomp PolyRaw.snd PolyRaw.fst)) raw_natEqZero) PolyRaw.nil
    (PolyRaw.singleton (PolyRaw.pair hc hs))).congr fun _ => rfl

/-- **The encoded Pauli Hamiltonian of an embedded operator is raw polynomial-time.** If the list
of addresses is computed in polynomial time and every entry of the encoded operator is computed in
polynomial time, then so is the encoded Pauli Hamiltonian. -/
private theorem raw_localPauliHamEnc {k : ℕ} {L : α → List ℕ} {E : α → GaussEnc k}
    (hL : PolyRaw L) (hE : EntPoly E) : PolyRaw (fun x => localPauliHamEnc (L x) (E x)) :=
  (flatMapConst (labelPairs k)
    (F := fun x p => termRow (localCoeffEnc (E x) p.1 p.2) (labelStringEnc (L x) p.1 p.2))
    fun p _ => raw_termRow (raw_localCoeffEnc hE p.1 p.2)
      (raw_labelStringEnc hL p.1 p.2)).congr fun _ => rfl

end Ops

/-! ### Propagation terms by window shape -/

-- The bits of the unary clock state at time `s` on a list of clock qubits.
private def patOf (w : List ℕ) (s : ℕ) : Fin w.length → ZMod 2 :=
  fun i => if w.get i < s then 1 else 0

private def propEncP (N : ℕ) (w : List ℕ) (s s' : ℕ) (g : QGate) : PauliHamEnc :=
  propEncL N w.length w (patOf w s) (patOf w s') g

-- The propagation term in each of the four shapes of its clock window.
private def propShape (N T t : ℕ) (g : QGate) : PauliHamEnc :=
  if 2 ≤ t then
    if t < T then propEncL N 3 [t - 2, t - 1, t] ![1, 1, 0] ![1, 0, 0] g
    else propEncL N 2 [t - 2, t - 1] ![1, 1] ![1, 0] g
  else if t < T then propEncL N 2 [t - 1, t] ![1, 0] ![0, 0] g
    else propEncL N 1 [t - 1] ![1] ![0] g

private theorem propTermEnc_eq_shape {N T t : ℕ} (g : QGate) (ht : 1 ≤ t) :
    propTermEnc N T t g = propShape N T t g := by
  change propEncP N (clockWindow T t) t (t - 1) g = _
  unfold propShape
  by_cases h2 : 2 ≤ t <;> by_cases hT : t < T
  · rw [ite_eq_left h2, ite_eq_left hT, show clockWindow T t = [t - 2, t - 1, t] by
      simp [clockWindow, h2, hT]]
    have e1 : patOf [t - 2, t - 1, t] t = (![1, 1, 0] : Fin 3 → ZMod 2) := by
      funext i
      fin_cases i <;> simp [patOf] <;> omega
    have e2 : patOf [t - 2, t - 1, t] (t - 1) = (![1, 0, 0] : Fin 3 → ZMod 2) := by
      funext i
      fin_cases i <;> simp [patOf]
      omega
    unfold propEncP
    rw [e1, e2]
    rfl
  · rw [ite_eq_left h2, ite_eq_right hT, show clockWindow T t = [t - 2, t - 1] by
      simp [clockWindow, h2, hT]]
    have e1 : patOf [t - 2, t - 1] t = (![1, 1] : Fin 2 → ZMod 2) := by
      funext i
      fin_cases i <;> simp [patOf] <;> omega
    have e2 : patOf [t - 2, t - 1] (t - 1) = (![1, 0] : Fin 2 → ZMod 2) := by
      funext i
      fin_cases i <;> simp [patOf]
      omega
    unfold propEncP
    rw [e1, e2]
    rfl
  · rw [ite_eq_right h2, ite_eq_left hT, show clockWindow T t = [t - 1, t] by
      simp [clockWindow, h2, hT]]
    have e1 : patOf [t - 1, t] t = (![1, 0] : Fin 2 → ZMod 2) := by
      funext i
      fin_cases i <;> simp [patOf]
      omega
    have e2 : patOf [t - 1, t] (t - 1) = (![0, 0] : Fin 2 → ZMod 2) := by
      funext i
      fin_cases i <;> simp [patOf]
    unfold propEncP
    rw [e1, e2]
    rfl
  · rw [ite_eq_right h2, ite_eq_right hT, show clockWindow T t = [t - 1] by
      simp [clockWindow, h2, hT]]
    have e1 : patOf [t - 1] t = (![1] : Fin 1 → ZMod 2) := by
      funext i
      fin_cases i
      simp [patOf]
      omega
    have e2 : patOf [t - 1] (t - 1) = (![0] : Fin 1 → ZMod 2) := by
      funext i
      fin_cases i
      simp [patOf]
    unfold propEncP
    rw [e1, e2]
    rfl

section PropTerm

variable {α : Type} [BitstringEncoding α]

private theorem raw_propEncL (l : ℕ) (p p' : Fin l → ZMod 2) {Nf : α → ℕ} {w : α → List ℕ}
    {g : α → QGate} (hN : PolyRaw Nf) (hw : PolyRaw w) (hg : PolyRaw g) :
    PolyRaw (fun x => propEncL (Nf x) l (w x) p p' (g x)) := by
  have hL : PolyRaw (fun x => [(g x).1, (g x).2.1] ++ (w x).map (Nf x + ·)) :=
    PolyRaw.append (PolyRaw.cons (pcomp hg PolyRaw.fst)
      (PolyRaw.cons (pcomp hg (pcomp PolyRaw.snd PolyRaw.fst)) PolyRaw.nil))
      ((PolyRaw.listMap (h := w) (f := fun x v => Nf x + v) hw
        (add2 (pcomp PolyRaw.fst hN) PolyRaw.snd)).congr fun _ => rfl)
  exact (raw_localPauliHamEnc (k := 2 + l) hL
    (entPoly_transitionE (entPoly_gateE hg) p p')).congr fun _ => rfl

private theorem raw_propTermEnc {Nf Tf tf : α → ℕ} {g : α → QGate} (hN : PolyRaw Nf)
    (hT : PolyRaw Tf) (ht : PolyRaw tf) (hg : PolyRaw g) (h1 : ∀ x, 1 ≤ tf x) :
    PolyRaw (fun x => propTermEnc (Nf x) (Tf x) (tf x) (g x)) := by
  have h2 := sub2 ht (PolyRaw.const 2)
  have h1' := sub2 ht (PolyRaw.const 1)
  have hshape : PolyRaw (fun x => propShape (Nf x) (Tf x) (tf x) (g x)) := by
    unfold propShape
    exact ite_dec (P := fun x => 2 ≤ tf x) (le2 (PolyRaw.const 2) ht)
        (ite_dec (P := fun x => tf x < Tf x) (lt2 ht hT)
          (raw_propEncL 3 ![1, 1, 0] ![1, 0, 0] hN
            (PolyRaw.cons h2 (PolyRaw.cons h1' (PolyRaw.cons ht PolyRaw.nil))) hg)
          (raw_propEncL 2 ![1, 1] ![1, 0] hN (PolyRaw.cons h2 (PolyRaw.cons h1' PolyRaw.nil)) hg))
        (ite_dec (P := fun x => tf x < Tf x) (lt2 ht hT)
          (raw_propEncL 2 ![1, 0] ![0, 0] hN (PolyRaw.cons h1' (PolyRaw.cons ht PolyRaw.nil)) hg)
          (raw_propEncL 1 ![1] ![0] hN (PolyRaw.cons h1' PolyRaw.nil) hg))
  exact hshape.congr fun x => (propTermEnc_eq_shape (g x) (h1 x)).symm

end PropTerm

/-! ### The whole expansion -/

/-- **The encoded Pauli expansion is raw polynomial-time.** Let the input bits $x$, the witness
size $m$, the ancilla count $a$ and the gate list be raw polynomial-time maps of some data $d$,
and let $r$ be a polynomial with $a(d) \le r(|e(d)|)$ for every $d$, where $e$ is the canonical
bitstring encoding. Then the encoded Pauli expansion of the Feynman–Kitaev Hamiltonian of
$x(d)$, $m(d)$, $a(d)$ and the gate list is raw polynomial-time in $d$: some polynomial-time map of
bit strings sends the encoding of every $d$ to the encoding of the expansion.

Source: derived here. -/
theorem polyRaw_fkPauliTermsEnc {α : Type} [BitstringEncoding α] {X : α → List Bool}
    {M A : α → ℕ} {G : α → List QGate} (hX : PolyRaw X) (hM : PolyRaw M) (hA : PolyRaw A)
    (hG : PolyRaw G) (r : Polynomial ℕ) (hr : ∀ d, A d ≤ r.eval (bitEncode d).length) :
    PolyRaw (fun d => fkPauliTermsEnc (X d) (M d) (A d) (G d)) := by
  have hN : PolyRaw (fun d => (X d).length + M d + A d) :=
    add2 (add2 (pcomp hX PolyRaw.length) hM) hA
  have hT : PolyRaw (fun d => (G d).length) := pcomp hG PolyRaw.length
  -- Input terms.
  have hIn : PolyRaw (fun p : α × (Bool × ℕ) => inputAt ((X p.1).length + M p.1 + A p.1) p.2) :=
    (raw_localPauliHamEnc (L := fun p : α × (Bool × ℕ) =>
        [p.2.2, (X p.1).length + M p.1 + A p.1 + 0])
      (PolyRaw.cons (pcomp PolyRaw.snd PolyRaw.snd)
        (PolyRaw.cons (add2 (pcomp PolyRaw.fst hN) (PolyRaw.const 0)) PolyRaw.nil))
      (entPoly_inputE (pcomp PolyRaw.snd PolyRaw.fst))).congr fun _ => rfl
  have p1 : PolyRaw (fun d => (X d).zipIdx.flatMap (inputAt ((X d).length + M d + A d))) :=
    (PolyRaw.listFlatMap (h := fun d => (X d).zipIdx)
      (f := fun d bq => inputAt ((X d).length + M d + A d) bq)
      (pcomp hX PolyRaw.zipIdx) hIn).congr fun _ => rfl
  -- Ancilla terms.
  have hAnc : PolyRaw (fun p : α × ℕ =>
      ancillaAt ((X p.1).length + M p.1 + A p.1) ((X p.1).length + M p.1) p.2) :=
    (raw_localPauliHamEnc (L := fun p : α × ℕ =>
        [(X p.1).length + M p.1 + p.2, (X p.1).length + M p.1 + A p.1 + 0])
      (PolyRaw.cons (add2 (pcomp PolyRaw.fst (add2 (pcomp hX PolyRaw.length) hM)) PolyRaw.snd)
        (PolyRaw.cons (add2 (pcomp PolyRaw.fst hN) (PolyRaw.const 0)) PolyRaw.nil))
      (EntPoly.const (inputE false))).congr fun _ => rfl
  have p2 : PolyRaw (fun d => (List.range (A d)).flatMap
      (ancillaAt ((X d).length + M d + A d) ((X d).length + M d))) :=
    (PolyRaw.listFlatMap (h := fun d => List.range (A d))
      (f := fun d j => ancillaAt ((X d).length + M d + A d) ((X d).length + M d) j)
      (PolyRaw.range hA r hr) hAnc).congr fun _ => rfl
  -- Output term.
  have p3 : PolyRaw (fun d => outputEnc ((X d).length + M d + A d) (G d).length) :=
    (raw_localPauliHamEnc (L := fun d => [0, (X d).length + M d + A d + ((G d).length - 1)])
      (PolyRaw.cons (PolyRaw.const 0) (PolyRaw.cons (add2 hN (sub2 hT (PolyRaw.const 1)))
        PolyRaw.nil)) (EntPoly.const outputE)).congr fun _ => rfl
  -- Clock terms.
  have hClock : PolyRaw (fun p : α × ℕ => clockAt ((X p.1).length + M p.1 + A p.1) p.2) :=
    (raw_localPauliHamEnc (L := fun p : α × ℕ => [(X p.1).length + M p.1 + A p.1 + p.2,
        (X p.1).length + M p.1 + A p.1 + (p.2 + 1)])
      (PolyRaw.cons (add2 (pcomp PolyRaw.fst hN) PolyRaw.snd)
        (PolyRaw.cons (add2 (pcomp PolyRaw.fst hN) (add2 PolyRaw.snd (PolyRaw.const 1)))
          PolyRaw.nil))
      (EntPoly.const clockE)).congr fun _ => rfl
  have hRange : PolyRaw (fun gs : List QGate => List.range (gs.length - 1)) :=
    PolyRaw.range (sub2 PolyRaw.length (PolyRaw.const 1)) Polynomial.X fun gs => by
      have := PolyRaw.length_le_encode_list gs
      rw [Polynomial.eval_X]
      omega
  have p4 : PolyRaw (fun d => (List.range ((G d).length - 1)).flatMap
      (clockAt ((X d).length + M d + A d))) :=
    (PolyRaw.listFlatMap (h := fun d => List.range ((G d).length - 1))
      (f := fun d r => clockAt ((X d).length + M d + A d) r) (pcomp hG hRange) hClock).congr
      fun _ => rfl
  -- Propagation terms.
  have hProp : PolyRaw (fun p : α × (QGate × ℕ) =>
      propAt ((X p.1).length + M p.1 + A p.1) (G p.1).length p.2) :=
    (raw_propTermEnc (pcomp PolyRaw.fst hN) (pcomp PolyRaw.fst hT)
      (add2 (pcomp PolyRaw.snd PolyRaw.snd) (PolyRaw.const 1)) (pcomp PolyRaw.snd PolyRaw.fst)
      fun _ => Nat.le_add_left 1 _).congr fun _ => rfl
  have p5 : PolyRaw (fun d => (G d).zipIdx.flatMap
      (propAt ((X d).length + M d + A d) (G d).length)) :=
    (PolyRaw.listFlatMap (h := fun d => (G d).zipIdx)
      (f := fun d gi => propAt ((X d).length + M d + A d) (G d).length gi)
      (pcomp hG PolyRaw.zipIdx) hProp).congr fun _ => rfl
  exact (PolyRaw.append (PolyRaw.append (PolyRaw.append (PolyRaw.append p1 p2) p3) p4) p5).congr
    fun _ => rfl

private theorem raw_unary : PolyRaw (fun p : List Bool × ℕ × List Bool × List QGate =>
    fkPauliTermsEnc p.1 p.2.1 p.2.2.1.length p.2.2.2) :=
  polyRaw_fkPauliTermsEnc PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.fst)
    (pcomp (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)) PolyRaw.length)
    (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.snd)) Polynomial.X fun p => by
      have := PolyRaw.length_le_encode_list p.2.2.1
      simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
      omega

/-- **The encoded Pauli expansion is polynomial-time computable.** The map sending a bit string
$x$, a witness size $m$ in binary, a bit string $u$ whose length is the ancilla count, and a gate
list to the encoded Pauli expansion of the Feynman–Kitaev Hamiltonian of $x$, $m$, $|u|$ and the
gate list is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_fkPauliTermsEnc :
    IsPolyTime (fun p : List Bool × ℕ × List Bool × List QGate =>
      fkPauliTermsEnc p.1 p.2.1 p.2.2.1.length p.2.2.2) :=
  raw_unary.isPolyTime

-- The encoding of the image of a raw polynomial-time map has polynomial length.
private theorem polyRaw_length_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : PolyRaw g) :
    ∃ q : Polynomial ℕ, ∀ a, (bitEncode (g a)).length ≤ q.eval (bitEncode a).length := by
  obtain ⟨F, hF, hFe⟩ := hg
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hF
  exact ⟨q, fun a => hFe a ▸ hq _⟩

/-- **The encoded Pauli expansion has polynomial size.** There is a polynomial $q$ such that for
every bit string $x$, witness size $m$, bit string $u$ and gate list, the encoding of the encoded
Pauli expansion of the Feynman–Kitaev Hamiltonian of $x$, $m$, $|u|$ and the gate list has length
at most $q$ of the length of the encoding of $(x, m, u, \text{gates})$.

Source: derived here. -/
theorem length_fkPauliTermsEnc_le :
    ∃ q : Polynomial ℕ, ∀ (x : List Bool) (m : ℕ) (u : List Bool) (gs : List QGate),
      (bitEncode (fkPauliTermsEnc x m u.length gs)).length ≤
        q.eval (bitEncode (x, m, u, gs)).length := by
  obtain ⟨q, hq⟩ := polyRaw_length_bound raw_unary
  exact ⟨q, fun x m u gs => hq (x, m, u, gs)⟩

end Cslib.Complexity.Classes.QMA.FeynmanKitaev.PolyTime
