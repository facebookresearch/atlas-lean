/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.PolyTimeHam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The stages of the locality reduction are polynomial-time

For maps $n$, $\delta$, $H$ from a type with a canonical bitstring encoding to qubit counts,
accuracies and Pauli Hamiltonians that are raw polynomial-time on canonical encodings, this module
proves that the outputs of each stage of the locality reduction are again raw polynomial-time on
canonical encodings:

* a subdivision round (`polyHam_subdivisionStep`): the coupling parameter, the penalties and
  couplings of the gadget terms (including the lower rational square root, computed from the
  reduced numerator and denominator by the binary integer square root), and the halves of the
  strings;
* the three-body reduction (`polyHam_threeBodyStep`): the coupling parameter, the pair terms, the
  two-local remainder and the factor terms of the parallel gadget, written with explicit qubit
  positions (`threeBodyOut_eq`);
* the emission of valid two-local terms (`polyRaw_emit`), with its scale and shift
  (`polyRat_emitScale`, `polyRat_emitShift`): the two qubits of every string, the bit labels at
  these qubits (by exclusive-or folds), and the sixteen encoded entries of every term, for each of
  the sixteen label patterns.

Every encoded rational the emission writes is the canonical encoding `ratEncOfRat` of its value,
exactly as in the definition of the emitted terms, so the emitted list is reproduced literally.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime

set_option autoImplicit false

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatNormalize
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (pcomp add2 mul2 div2 le2 eq2 ite_dec)
open Cslib.Complexity.PolynomialEncoding.BinaryNatSqrt
open Cslib.Complexity.Classes.QMA.SubdivisionGadget Cslib.Complexity.Classes.QMA.ThreeBodyGadget
open Cslib.Complexity.Classes.QuantumGates (ratEncOfRat toRat_ratEncOfRat gaussRatEnc)

section Stages

variable {α : Type} [BitstringEncoding α]

/-! ### Rational functions of the gadgets -/

theorem polyRat_sqrtLowerRat {q : α → ℚ} (hq : PolyRat q) :
    PolyRat (fun a => sqrtLowerRat (q a)) :=
  (PolyRat.div (PolyRat.natCast (pcomp (mul2 (PolyRat.num hq) (PolyRat.den hq)) polyRaw_natSqrt))
    (PolyRat.natCast (PolyRat.den hq))).congr fun _ => rfl

theorem polyRat_ratSign {c : α → ℚ} (hc : PolyRat c) : PolyRat (fun a => ratSign (c a)) :=
  (PolyRat.ite_dec (P := fun a => 0 ≤ c a) (PolyRat.nonneg hc) (PolyRat.const 1)
    (PolyRat.const (-1))).congr fun _ => rfl

theorem polyRat_ratCoupling {c t : α → ℚ} (hc : PolyRat c) (ht : PolyRat t) :
    PolyRat (fun a => ratCoupling (c a) (t a)) :=
  (PolyRat.mul (polyRat_sqrtLowerRat (PolyRat.abs hc)) ht).congr fun _ => rfl

theorem polyRat_ratPenalty {c t : α → ℚ} (hc : PolyRat c) (ht : PolyRat t) :
    PolyRat (fun a => ratPenalty (c a) (t a)) :=
  (PolyRat.ite_dec (P := fun a => c a = 0) (PolyRat.eqZero hc) (PolyRat.pow ht 2)
    (PolyRat.div (PolyRat.mul (PolyRat.const 2) (PolyRat.pow (polyRat_ratCoupling hc ht) 2))
      (PolyRat.abs hc))).congr fun _ => rfl

theorem polyRat_subdivisionThreshold {M : α → ℕ} {C h ε : α → ℚ} (hM : PolyRaw M)
    (hC : PolyRat C) (hh : PolyRat h) (hε : PolyRat ε) :
    PolyRat (fun a => subdivisionThreshold (M a) (C a) (h a) (ε a)) := by
  have hm := PolyRat.natCast hM
  have k : ∀ q : ℚ, PolyRat (fun _ : α => q) := PolyRat.const
  have e1 := PolyRat.add (PolyRat.add hh (PolyRat.mul (k 2) hC)) hε
  refine (PolyRat.add (PolyRat.add (PolyRat.add (PolyRat.mul (k 4) e1) (PolyRat.mul (k 8) hh))
    (PolyRat.mul (PolyRat.mul (PolyRat.mul (k 128) hm) (k 4)) hC))
    (PolyRat.div (PolyRat.add (PolyRat.add (PolyRat.add (PolyRat.mul (PolyRat.mul (k 9) hC) e1)
      (PolyRat.mul (PolyRat.mul (k 12) hC) hh)) (PolyRat.mul (k 3) (PolyRat.pow hh 2)))
      (PolyRat.mul (PolyRat.mul (PolyRat.mul (k 768) (PolyRat.pow hm 2)) (PolyRat.pow (k 4) 2))
        (PolyRat.pow hC 2))) hε)).congr fun _ => rfl

/-! ### Subdivision rounds -/

theorem polyRaw_isHeavy : PolyRaw (fun e : RatEnc × StringEnc => IsHeavy (decodeTerm e)) :=
  (le2 (PolyRaw.const 4) (PolyStr.length polyStr_str)).congr fun _ => rfl

theorem PolyHam.heavyPart {H : α → PauliHam} (hH : PolyHam H) :
    PolyHam (fun a => heavyPart (H a)) :=
  (PolyHam.filter (p := IsHeavy) hH polyRaw_isHeavy).congr fun _ => rfl

theorem PolyHam.lightPart {H : α → PauliHam} (hH : PolyHam H) :
    PolyHam (fun a => lightPart (H a)) :=
  (PolyHam.filter (p := fun t => !IsHeavy t) hH
    (PolyRaw.boolOp (fun x _ => !x) polyRaw_isHeavy polyRaw_isHeavy)).congr fun _ => rfl

theorem polyRat_subdivisionParam {H : α → PauliHam} {δ : α → ℚ} (hH : PolyHam H)
    (hδ : PolyRat δ) : PolyRat (fun a => subdivisionParam (H a) (δ a)) :=
  (PolyRat.add (PolyRat.mul (PolyRat.const 2) (polyRat_subdivisionThreshold
    (PolyHam.length (PolyHam.heavyPart hH)) (PolyHam.normBound (PolyHam.heavyPart hH))
    (PolyHam.normBound (PolyHam.lightPart hH)) hδ)) (PolyRat.const 2)).congr fun _ => rfl

theorem polyRat_subdivisionShift {H : α → PauliHam} (hH : PolyHam H) :
    PolyRat (fun a => subdivisionShift (H a)) :=
  (PolyRat.neg (PolyHam.normBound (PolyHam.heavyPart hH))).congr fun _ => rfl

theorem polyHam_subdivisionTerms {n j : α → ℕ} {t c : α → ℚ} {s : α → PauliString}
    (hn : PolyRaw n) (hj : PolyRaw j) (ht : PolyRat t) (hc : PolyRat c) (hs : PolyStr s) :
    PolyHam (fun a => subdivisionTerms (n a) (t a) (j a) (c a, s a)) := by
  have hq : PolyRaw (fun a => n a + j a) := add2 hn hj
  have hpen := polyRat_ratPenalty hc ht
  have hcpl := polyRat_ratCoupling hc ht
  have hk : PolyRaw (fun a => (s a).length / 2) := div2 (PolyStr.length hs) (PolyRaw.const 2)
  have hfirst : PolyStr (fun a => firstHalf (s a) ++ [(n a + j a, PauliLetter.X)]) :=
    (PolyStr.append (PolyStr.take hs hk)
      (PolyStr.singleton (PolyEntry.mk hq PauliLetter.X))).congr fun _ => rfl
  have hsecond : PolyStr (fun a => secondHalf (s a) ++ [(n a + j a, PauliLetter.X)]) :=
    (PolyStr.append (PolyStr.drop hs hk)
      (PolyStr.singleton (PolyEntry.mk hq PauliLetter.X))).congr fun _ => rfl
  exact (PolyHam.cons (PolyTerm.mk (PolyRat.div hpen (PolyRat.const 2)) PolyStr.nil)
    (PolyHam.cons (PolyTerm.mk (PolyRat.neg (PolyRat.div hpen (PolyRat.const 2)))
      (PolyStr.singleton (PolyEntry.mk hq PauliLetter.Z)))
    (PolyHam.cons (PolyTerm.mk hcpl hfirst)
      (PolyHam.singleton (PolyTerm.mk (PolyRat.neg (PolyRat.mul hcpl (polyRat_ratSign hc)))
        hsecond))))).congr fun _ => rfl

/-- **A subdivision round is polynomial-time.** If $n$, $\delta$ and $H$ are raw polynomial-time
on canonical encodings, then so are the new number of qubits and the new Hamiltonian of a
subdivision round at accuracy $\delta$.

Source: derived here. -/
theorem polyHam_subdivisionStep {n : α → ℕ} {δ : α → ℚ} {H : α → PauliHam} (hn : PolyRaw n)
    (hδ : PolyRat δ) (hH : PolyHam H) :
    PolyRaw (fun a => (subdivisionStep (n a) (δ a) (H a)).1) ∧
      PolyHam (fun a => (subdivisionStep (n a) (δ a) (H a)).2) := by
  have hheavy := PolyHam.heavyPart hH
  refine ⟨(add2 hn (PolyHam.length hheavy)).congr fun _ => rfl, ?_⟩
  have hin : PolyHam (fun p : α × ((RatEnc × StringEnc) × ℕ) =>
      subdivisionTerms (n p.1) (subdivisionParam (H p.1) (δ p.1)) p.2.2 (decodeTerm p.2.1)) :=
    polyHam_subdivisionTerms (pcomp PolyRaw.fst hn) (pcomp PolyRaw.snd PolyRaw.snd)
      (PolyRat.comp PolyRaw.fst (polyRat_subdivisionParam hH hδ))
      (PolyRat.comp (pcomp PolyRaw.snd PolyRaw.fst) polyRat_coef)
      (PolyStr.comp (pcomp PolyRaw.snd PolyRaw.fst) polyStr_str)
  exact (PolyHam.append (PolyHam.lightPart hH)
    (PolyHam.flatMapIdx (H := fun a => heavyPart (H a))
      (f := fun a j t => subdivisionTerms (n a) (subdivisionParam (H a) (δ a)) j t) hheavy
      hin)).congr fun _ => rfl

/-! ### The three-body reduction -/

/-- **Pair terms of a gadget with explicit positions.** The pair terms of gadget $k$, on the
mediators $3k$, $3k + 1$, $3k + 2$. -/
def pairsListN (k : ℕ) : PauliHam :=
  [(1, []), (-1, [(0 + 3 * k, PauliLetter.Z), (1 + 3 * k, PauliLetter.Z)]),
    (1, []), (-1, [(0 + 3 * k, PauliLetter.Z), (2 + 3 * k, PauliLetter.Z)]),
    (1, []), (-1, [(1 + 3 * k, PauliLetter.Z), (2 + 3 * k, PauliLetter.Z)])]

/-- **Flip of one mediator with an explicit position.** -/
def xListN (k : ℕ) : PauliHam := [(1, [(k, PauliLetter.X)])]

theorem pairsList_eq {M : ℕ} (j : Fin M) : pairsList j = pairsListN j.val := rfl

theorem xList_eq {M : ℕ} (j : Fin M) (i : Fin 3) : xList (j, i) = xListN (i.val + 3 * j.val) :=
  rfl

/-- **Pair part of one gadget.** -/
def tbPairs (N : ℕ) (t : ℚ) (k : ℕ) : PauliHam :=
  scaleHam (t ^ 3 / 4) (tensorHam N oneList (pairsListN k))

/-- **Square part of one gadget.** -/
def tbSquares (N : ℕ) (t : ℚ) (T : ℚ × PauliString) : PauliHam :=
  scaleHam t (tensorHam N (bsqList T 0) oneList) ++
    (scaleHam t (tensorHam N (bsqList T 1) oneList) ++
      scaleHam t (tensorHam N (bsqList T 2) oneList))

/-- **Factor part of one gadget.** -/
def tbFactors (N : ℕ) (t : ℚ) (k : ℕ) (T : ℚ × PauliString) : PauliHam :=
  scaleHam (-(t ^ 2)) (tensorHam N (bList T 0) (xListN (0 + 3 * k))) ++
    (scaleHam (-(t ^ 2)) (tensorHam N (bList T 1) (xListN (1 + 3 * k))) ++
      scaleHam (-(t ^ 2)) (tensorHam N (bList T 2) (xListN (2 + 3 * k))))

omit [BitstringEncoding α] in
private theorem finRange_three {β : Type} (F : Fin 3 → List β) :
    (List.finRange 3).flatMap F = F 0 ++ (F 1 ++ F 2) := by
  simp [List.finRange_succ, List.flatMap_cons]

/-- **The three-body output with explicit positions.** -/
theorem threeBodyOut_eq (N : ℕ) (t : ℚ) (H : PauliHam) :
    threeBodyOut N t H =
      (List.finRange (cubicPart H).length).flatMap (fun j => tbPairs N t j.val) ++
        tensorHam N (yList H) oneList ++
        (List.finRange (cubicPart H).length).flatMap (fun j => tbSquares N t (cubicPart H)[j.1]) ++
        (List.finRange (cubicPart H).length).flatMap
          (fun j => tbFactors N t j.val (cubicPart H)[j.1]) := by
  simp only [threeBodyOut, finRange_three]
  rfl

theorem polyRaw_isCubic : PolyRaw (fun e : RatEnc × StringEnc => IsCubic (decodeTerm e)) :=
  (eq2 (PolyStr.length polyStr_str) (PolyRaw.const 3)).congr fun _ => rfl

theorem PolyHam.cubicPart {H : α → PauliHam} (hH : PolyHam H) :
    PolyHam (fun a => cubicPart (H a)) :=
  (PolyHam.filter (p := IsCubic) hH polyRaw_isCubic).congr fun _ => rfl

theorem PolyHam.quadPart {H : α → PauliHam} (hH : PolyHam H) :
    PolyHam (fun a => quadPart (H a)) :=
  (PolyHam.filter (p := fun t => !IsCubic t) hH
    (PolyRaw.boolOp (fun x _ => !x) polyRaw_isCubic polyRaw_isCubic)).congr fun _ => rfl

theorem polyEntry_cubicEntry {s : α → PauliString} (hs : PolyStr s) (i : ℕ) :
    PolyEntry (fun a => cubicEntry (s a) i) :=
  (PolyStr.getD hs (PolyRaw.const i)).congr fun _ => rfl

theorem polyHam_yTerms {c : α → ℚ} {s : α → PauliString} (hc : PolyRat c) (hs : PolyStr s) :
    PolyHam (fun a => yTerms (c a, s a)) := by
  have e0 := polyEntry_cubicEntry hs 0
  have e1 := polyEntry_cubicEntry hs 1
  have e2 := polyEntry_cubicEntry hs 2
  have ha := PolyRat.abs hc
  have hn := PolyRat.neg hc
  exact (PolyHam.cons (PolyTerm.mk ha PolyStr.nil)
    (PolyHam.cons (PolyTerm.mk ha (PolyStr.singleton e0))
    (PolyHam.cons (PolyTerm.mk ha (PolyStr.singleton e1))
    (PolyHam.cons (PolyTerm.mk ha (PolyStr.cons e0 (PolyStr.singleton e1)))
    (PolyHam.cons (PolyTerm.mk hn (PolyStr.singleton e2))
    (PolyHam.cons (PolyTerm.mk hn (PolyStr.cons e0 (PolyStr.singleton e2)))
    (PolyHam.singleton (PolyTerm.mk hn (PolyStr.cons e1 (PolyStr.singleton e2)))))))))).congr
    fun _ => rfl

theorem PolyHam.yList {H : α → PauliHam} (hH : PolyHam H) : PolyHam (fun a => yList (H a)) :=
  (PolyHam.append (PolyHam.quadPart hH) (PolyHam.flatMapHam (f := fun _ t => yTerms t)
    (PolyHam.cubicPart hH) (polyHam_yTerms (PolyRat.comp PolyRaw.snd polyRat_coef)
      (PolyStr.comp PolyRaw.snd polyStr_str)))).congr fun _ => rfl

theorem PolyHam.const (H : PauliHam) : PolyHam (fun _ : α => H) := PolyRaw.const _

theorem polyHam_projList {e : α → ℕ × PauliLetter} {σ : α → ℚ} (he : PolyEntry e)
    (hσ : PolyRat σ) : PolyHam (fun a => projList (e a) (σ a)) :=
  (PolyHam.cons (PolyTerm.mk (PolyRat.const (1 / 2)) PolyStr.nil)
    (PolyHam.singleton (PolyTerm.mk (PolyRat.div hσ (PolyRat.const 2))
      (PolyStr.singleton he)))).congr fun _ => rfl

theorem polyHam_tbPairs {N k : α → ℕ} {t : α → ℚ} (hN : PolyRaw N) (hk : PolyRaw k)
    (ht : PolyRat t) : PolyHam (fun a => tbPairs (N a) (t a) (k a)) := by
  have p : ∀ i : ℕ, PolyEntry (fun a => (i + 3 * k a, PauliLetter.Z)) := fun i =>
    PolyEntry.mk (add2 (PolyRaw.const i) (mul2 (PolyRaw.const 3) hk)) _
  have pr : ∀ i i' : ℕ, PolyTerm (fun a =>
      ((-1 : ℚ), [(i + 3 * k a, PauliLetter.Z), (i' + 3 * k a, PauliLetter.Z)])) := fun i i' =>
    PolyTerm.mk (PolyRat.const (-1)) (PolyStr.cons (p i) (PolyStr.singleton (p i')))
  have one : PolyTerm (fun _ : α => ((1 : ℚ), ([] : PauliString))) :=
    PolyTerm.mk (PolyRat.const 1) PolyStr.nil
  have hP : PolyHam (fun a => pairsListN (k a)) :=
    (PolyHam.cons one (PolyHam.cons (pr 0 1) (PolyHam.cons one (PolyHam.cons (pr 0 2)
      (PolyHam.cons one (PolyHam.singleton (pr 1 2))))))).congr fun _ => rfl
  exact (PolyHam.scale (PolyRat.div (PolyRat.pow ht 3) (PolyRat.const 4))
    (PolyHam.tensor hN (PolyHam.const oneList) hP)).congr fun _ => rfl

theorem polyHam_bLists {c : α → ℚ} {s : α → PauliString} (hc : PolyRat c) (hs : PolyStr s) :
    PolyHam (fun a => bList (c a, s a) 0) ∧ PolyHam (fun a => bList (c a, s a) 1) ∧
      PolyHam (fun a => bList (c a, s a) 2) ∧ PolyHam (fun a => bsqList (c a, s a) 0) ∧
      PolyHam (fun a => bsqList (c a, s a) 1) ∧ PolyHam (fun a => bsqList (c a, s a) 2) := by
  have p0 := polyHam_projList (polyEntry_cubicEntry hs 0) (PolyRat.const 1)
  have p1 := polyHam_projList (polyEntry_cubicEntry hs 1) (PolyRat.const 1)
  have p2 := polyHam_projList (polyEntry_cubicEntry hs 2) (PolyRat.neg (polyRat_ratSign hc))
  have hf : PolyRat (fun a => 4 * |c a| / 3) :=
    PolyRat.div (PolyRat.mul (PolyRat.const 4) (PolyRat.abs hc)) (PolyRat.const 3)
  exact ⟨(PolyHam.scale hf p0).congr fun _ => rfl, p1.congr fun _ => rfl,
    p2.congr fun _ => rfl, (PolyHam.scale (PolyRat.pow hf 2) p0).congr fun _ => rfl,
    p1.congr fun _ => rfl, p2.congr fun _ => rfl⟩

theorem polyHam_tbSquares {N : α → ℕ} {t c : α → ℚ} {s : α → PauliString} (hN : PolyRaw N)
    (ht : PolyRat t) (hc : PolyRat c) (hs : PolyStr s) :
    PolyHam (fun a => tbSquares (N a) (t a) (c a, s a)) := by
  obtain ⟨-, -, -, q0, q1, q2⟩ := polyHam_bLists hc hs
  have one := PolyHam.const (α := α) oneList
  exact (PolyHam.append (PolyHam.scale ht (PolyHam.tensor hN q0 one))
    (PolyHam.append (PolyHam.scale ht (PolyHam.tensor hN q1 one))
      (PolyHam.scale ht (PolyHam.tensor hN q2 one)))).congr fun _ => rfl

theorem polyHam_tbFactors {N k : α → ℕ} {t c : α → ℚ} {s : α → PauliString} (hN : PolyRaw N)
    (hk : PolyRaw k) (ht : PolyRat t) (hc : PolyRat c) (hs : PolyStr s) :
    PolyHam (fun a => tbFactors (N a) (t a) (k a) (c a, s a)) := by
  obtain ⟨b0, b1, b2, -, -, -⟩ := polyHam_bLists hc hs
  have x : ∀ i : ℕ, PolyHam (fun a => xListN (i + 3 * k a)) := fun i =>
    (PolyHam.singleton (PolyTerm.mk (PolyRat.const 1) (PolyStr.singleton
      (PolyEntry.mk (add2 (PolyRaw.const i) (mul2 (PolyRaw.const 3) hk)) PauliLetter.X)))).congr
      fun _ => rfl
  have hm : PolyRat (fun a => -(t a ^ 2)) := PolyRat.neg (PolyRat.pow ht 2)
  exact (PolyHam.append (PolyHam.scale hm (PolyHam.tensor hN b0 (x 0)))
    (PolyHam.append (PolyHam.scale hm (PolyHam.tensor hN b1 (x 1)))
      (PolyHam.scale hm (PolyHam.tensor hN b2 (x 2))))).congr fun _ => rfl

theorem polyRat_threeBodyParam {H : α → PauliHam} {ε : α → ℚ} (hH : PolyHam H)
    (hε : PolyRat ε) : PolyRat (fun a => threeBodyParam (H a) (ε a)) := by
  have hm := PolyRat.natCast (PolyHam.length (PolyHam.cubicPart hH))
  have hγ := PolyHam.normBound (PolyHam.yList hH)
  have hβ : PolyRat (fun a => tbBeta (H a)) :=
    (PolyRat.add (PolyRat.mul (PolyRat.const 2) (PolyHam.normBound (PolyHam.cubicPart hH)))
      (PolyRat.const 1)).congr fun _ => rfl
  have k : ∀ q : ℚ, PolyRat (fun _ : α => q) := PolyRat.const
  have hK : PolyRat (fun a => tbConst (cubicPart (H a)).length (normBound (yList (H a)))
      (tbBeta (H a))) :=
    (PolyRat.add (PolyRat.add (PolyRat.add (PolyRat.add (k 1) hγ)
      (PolyRat.mul (PolyRat.mul (k 3) hm) hβ))
      (PolyRat.mul (PolyRat.mul (k 3) hm) (PolyRat.pow hβ 2)))
      (PolyRat.mul (PolyRat.mul (k 6) hm) (PolyRat.pow hβ 3))).congr fun _ => rfl
  exact (PolyRat.div (PolyRat.mul (k 2000) (PolyRat.pow hK 4))
    (PolyRat.min hε (k 1))).congr fun _ => rfl

/-- **The three-body reduction is polynomial-time.** If $N$, $\varepsilon$ and $H$ are raw
polynomial-time on canonical encodings, then so are the new number of qubits and the new
Hamiltonian of the three-body reduction at accuracy $\varepsilon$.

Source: derived here. -/
theorem polyHam_threeBodyStep {N : α → ℕ} {ε : α → ℚ} {H : α → PauliHam} (hN : PolyRaw N)
    (hε : PolyRat ε) (hH : PolyHam H) :
    PolyRaw (fun a => (threeBodyStep (N a) (ε a) (H a)).1) ∧
      PolyHam (fun a => (threeBodyStep (N a) (ε a) (H a)).2) := by
  have hcub := PolyHam.cubicPart hH
  refine ⟨(add2 hN (mul2 (PolyHam.length hcub) (PolyRaw.const 3))).congr fun _ => rfl, ?_⟩
  have ht := polyRat_threeBodyParam hH hε
  have hN' : PolyRaw (fun p : α × ((RatEnc × StringEnc) × ℕ) => N p.1) := pcomp PolyRaw.fst hN
  have ht' : PolyRat (fun p : α × ((RatEnc × StringEnc) × ℕ) => threeBodyParam (H p.1) (ε p.1)) :=
    PolyRat.comp PolyRaw.fst ht
  have hk : PolyRaw (fun p : α × ((RatEnc × StringEnc) × ℕ) => p.2.2) :=
    pcomp PolyRaw.snd PolyRaw.snd
  have hc : PolyRat (fun p : α × ((RatEnc × StringEnc) × ℕ) => (decodeTerm p.2.1).1) :=
    PolyRat.comp (pcomp PolyRaw.snd PolyRaw.fst) polyRat_coef
  have hs : PolyStr (fun p : α × ((RatEnc × StringEnc) × ℕ) => (decodeTerm p.2.1).2) :=
    PolyStr.comp (pcomp PolyRaw.snd PolyRaw.fst) polyStr_str
  have pA := PolyHam.flatMapIdx (H := fun a => cubicPart (H a))
    (f := fun a k _ => tbPairs (N a) (threeBodyParam (H a) (ε a)) k) hcub
    (polyHam_tbPairs hN' hk ht')
  have pB : PolyHam (fun a => tensorHam (N a) (yList (H a)) oneList) :=
    PolyHam.tensor hN (PolyHam.yList hH) (PolyHam.const oneList)
  have pC := PolyHam.flatMapIdx (H := fun a => cubicPart (H a))
    (f := fun a _ T => tbSquares (N a) (threeBodyParam (H a) (ε a)) T) hcub
    (polyHam_tbSquares hN' ht' hc hs)
  have pD := PolyHam.flatMapIdx (H := fun a => cubicPart (H a))
    (f := fun a k T => tbFactors (N a) (threeBodyParam (H a) (ε a)) k T) hcub
    (polyHam_tbFactors hN' hk ht' hc hs)
  exact (PolyHam.append (PolyHam.append (PolyHam.append pA pB) pC) pD).congr fun a => by
    change _ = threeBodyOut (N a) (threeBodyParam (H a) (ε a)) (H a)
    rw [threeBodyOut_eq]

/-! ### Emission -/

-- Bits of a letter, as booleans.
private theorem xBit_eq (l : PauliLetter) : l.xBit = zbit (letterBits l).1 := by cases l <;> rfl

private theorem zBit_eq (l : PauliLetter) : l.zBit = zbit (letterBits l).2 := by cases l <;> rfl

/-- **Parity of a letter bit at a qubit.** The exclusive or, over the entries of the encoded
string at qubit $q$, of the selected bit of the letter. -/
def letterParity (sel : Bool × Bool → Bool) (s : PauliString) (q : ℕ) : Bool :=
  ((encString s).map fun e => decide (e.1 = q) && sel e.2).foldl xor false

omit [BitstringEncoding α] in
private theorem sum_zbit (l : List Bool) : (l.map zbit).sum = zbit (l.foldl xor false) := by
  suffices h : ∀ c : Bool, zbit c + (l.map zbit).sum = zbit (l.foldl xor c) by
    have h0 := h false
    rwa [show zbit false = 0 from rfl, zero_add] at h0
  induction l with
  | nil => intro c; simp
  | cons b l ih =>
    intro c
    rw [List.map_cons, List.sum_cons, ← add_assoc, List.foldl_cons, ← ih]
    congr 1
    cases b <;> cases c <;> rfl

theorem letterAt_eq (f : PauliLetter → ZMod 2) (sel : Bool × Bool → Bool)
    (hf : ∀ l, f l = zbit (sel (letterBits l))) (s : PauliString) (q : ℕ) :
    letterAt f s q = zbit (letterParity sel s q) := by
  rw [letterAt, letterParity, ← sum_zbit, encString, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, encEntry, hf]
  by_cases h : e.1 = q <;>
    simp [h, zbit,
      MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes.bit]

private theorem raw_xorFold : PolyRaw (fun l : List Bool => l.foldl xor false) := by
  have h := PolyRaw.foldl (γ := Bool) (α := Bool) (f := fun p => xor p.1 p.2)
    (PolyRaw.boolOp xor PolyRaw.fst PolyRaw.snd) (Polynomial.C 1) fun c l => by
      simp [PolyRaw.encode_bool]
  exact (pcomp (PolyRaw.pair (PolyRaw.const false) PolyRaw.id) h).congr fun _ => rfl

theorem polyRaw_letterParity {sel : Bool × Bool → Bool} (hsel : PolyRaw sel)
    {s : α → PauliString} {q : α → ℕ} (hs : PolyStr s) (hq : PolyRaw q) :
    PolyRaw (fun a => letterParity sel (s a) (q a)) := by
  have hf : PolyRaw (fun p : α × (ℕ × Bool × Bool) => decide (p.2.1 = q p.1) && sel p.2.2) :=
    PolyRaw.boolOp (fun x y => x && y) (eq2 (pcomp PolyRaw.snd PolyRaw.fst)
      (pcomp PolyRaw.fst hq)) (pcomp (pcomp PolyRaw.snd PolyRaw.snd) hsel)
  exact (pcomp (PolyRaw.listMap (h := fun a => encString (s a))
    (f := fun a e => decide (e.1 = q a) && sel e.2) hs hf) raw_xorFold).congr fun _ => rfl

/-- **Qubits of an emitted term by cases on the length.** -/
def emitSitesAlt (s : PauliString) : ℕ × ℕ :=
  if s.length = 1 then
    (if (s.getD 0 (0, PauliLetter.X)).1 = 0 then (0, 1) else (0, (s.getD 0 (0, PauliLetter.X)).1))
  else if s.length = 2 then
    (min (s.getD 0 (0, PauliLetter.X)).1 (s.getD 1 (0, PauliLetter.X)).1,
      max (s.getD 0 (0, PauliLetter.X)).1 (s.getD 1 (0, PauliLetter.X)).1)
  else (0, 1)

theorem emitSites_eq (s : PauliString) : emitSites s = emitSitesAlt s := by
  match s with
  | [] => rfl
  | [(q, l)] => simp [emitSites, emitSitesAlt]
  | [(q₁, l₁), (q₂, l₂)] => simp [emitSites, emitSitesAlt]
  | (q₁, l₁) :: (q₂, l₂) :: (q₃, l₃) :: l =>
    have h1 : ¬((q₁, l₁) :: (q₂, l₂) :: (q₃, l₃) :: l).length = 1 := by
      simp only [List.length_cons]; omega
    have h2 : ¬((q₁, l₁) :: (q₂, l₂) :: (q₃, l₃) :: l).length = 2 := by
      simp only [List.length_cons]; omega
    unfold emitSitesAlt
    simp only [h1, h2, ↓reduceIte]
    rfl

theorem polyRaw_emitSites {s : α → PauliString} (hs : PolyStr s) :
    PolyRaw (fun a => emitSites (s a)) := by
  have q0 : PolyRaw (fun a => ((s a).getD 0 (0, PauliLetter.X)).1) :=
    pcomp (PolyStr.getD hs (PolyRaw.const 0)) PolyRaw.fst
  have q1 : PolyRaw (fun a => ((s a).getD 1 (0, PauliLetter.X)).1) :=
    pcomp (PolyStr.getD hs (PolyRaw.const 1)) PolyRaw.fst
  have hl := PolyStr.length hs
  have hmin : PolyRaw (fun a => min ((s a).getD 0 (0, PauliLetter.X)).1
      ((s a).getD 1 (0, PauliLetter.X)).1) :=
    (ite_dec (le2 q0 q1) q0 q1).congr fun _ => (min_def _ _).symm
  have hmax : PolyRaw (fun a => max ((s a).getD 0 (0, PauliLetter.X)).1
      ((s a).getD 1 (0, PauliLetter.X)).1) :=
    (ite_dec (le2 q0 q1) q1 q0).congr fun _ => (max_def _ _).symm
  exact (ite_dec (eq2 hl (PolyRaw.const 1))
    (ite_dec (eq2 q0 (PolyRaw.const 0)) (PolyRaw.const (0, 1))
      (PolyRaw.pair (PolyRaw.const 0) q0))
    (ite_dec (eq2 hl (PolyRaw.const 2)) (PolyRaw.pair hmin hmax)
      (PolyRaw.const (0, 1)))).congr fun a => (emitSites_eq _).symm

/-- **The sixteen entries of an emitted term are raw polynomial-time** for fixed labels. -/
theorem polyRaw_entriesOfFn {g : α → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → RatEnc × RatEnc}
    (hg : ∀ p q, PolyRaw (fun a => g a p q)) : PolyRaw (fun a => entriesOfFn (g a)) := by
  refine (PolyRaw.cons (hg (0, 0) (0, 0)) <| PolyRaw.cons (hg (0, 0) (0, 1)) <|
    PolyRaw.cons (hg (0, 0) (1, 0)) <| PolyRaw.cons (hg (0, 0) (1, 1)) <|
    PolyRaw.cons (hg (0, 1) (0, 0)) <| PolyRaw.cons (hg (0, 1) (0, 1)) <|
    PolyRaw.cons (hg (0, 1) (1, 0)) <| PolyRaw.cons (hg (0, 1) (1, 1)) <|
    PolyRaw.cons (hg (1, 0) (0, 0)) <| PolyRaw.cons (hg (1, 0) (0, 1)) <|
    PolyRaw.cons (hg (1, 0) (1, 0)) <| PolyRaw.cons (hg (1, 0) (1, 1)) <|
    PolyRaw.cons (hg (1, 1) (0, 0)) <| PolyRaw.cons (hg (1, 1) (0, 1)) <|
    PolyRaw.cons (hg (1, 1) (1, 0)) <| PolyRaw.singleton (hg (1, 1) (1, 1))).congr
    fun _ => rfl

theorem polyRaw_termEntryFn {σ c : α → ℚ} (hσ : PolyRat σ) (hc : PolyRat c)
    (u v : Fin 2 → ZMod 2) (p q : Fin 2 × Fin 2) :
    PolyRaw (fun a => termEntryFn (σ a) (c a) u v p q) :=
  (PolyRaw.pair
    (PolyRat.div (PolyRat.add (PolyRat.mul hc (PolyRat.const (pauliEntry u v (toZ2 p) (toZ2 q)).1))
      (PolyRat.ite_dec (P := fun _ => toZ2 p = toZ2 q) (PolyRaw.const _) (PolyRat.abs hc)
        (PolyRat.const 0))) hσ)
    (PolyRat.div (PolyRat.mul hc (PolyRat.const (pauliEntry u v (toZ2 p) (toZ2 q)).2))
      hσ)).congr fun _ => rfl

-- Case distinction on a raw polynomial-time boolean.
private theorem bool_cases {β : Type} [BitstringEncoding β] {G : Bool → α → β} {k : α → Bool}
    (hG : ∀ b, PolyRaw (G b)) (hk : PolyRaw k) : PolyRaw (fun a => G (k a) a) :=
  (PolyRaw.ite hk (hG true) (hG false)).congr fun a => by cases k a <;> rfl

theorem polyRaw_emitTerm {σ c : α → ℚ} {s : α → PauliString} (hσ : PolyRat σ) (hc : PolyRat c)
    (hs : PolyStr s) : PolyRaw (fun a => emitTerm (σ a) (c a, s a)) := by
  have hsites := polyRaw_emitSites hs
  have hi : PolyRaw (fun a => (emitSites (s a)).1) := pcomp hsites PolyRaw.fst
  have hj : PolyRaw (fun a => (emitSites (s a)).2) := pcomp hsites PolyRaw.snd
  have hx1 := polyRaw_letterParity PolyRaw.fst hs hi
  have hx2 := polyRaw_letterParity PolyRaw.fst hs hj
  have hz1 := polyRaw_letterParity PolyRaw.snd hs hi
  have hz2 := polyRaw_letterParity PolyRaw.snd hs hj
  have hE : PolyRaw (fun a => entriesOfFn (termEntryFn (σ a) (c a)
      ![zbit (letterParity Prod.fst (s a) (emitSites (s a)).1),
        zbit (letterParity Prod.fst (s a) (emitSites (s a)).2)]
      ![zbit (letterParity Prod.snd (s a) (emitSites (s a)).1),
        zbit (letterParity Prod.snd (s a) (emitSites (s a)).2)])) := by
    refine bool_cases (G := fun b₁ a => entriesOfFn (termEntryFn (σ a) (c a)
      ![zbit b₁, zbit (letterParity Prod.fst (s a) (emitSites (s a)).2)]
      ![zbit (letterParity Prod.snd (s a) (emitSites (s a)).1),
        zbit (letterParity Prod.snd (s a) (emitSites (s a)).2)])) (fun b₁ => ?_) hx1
    refine bool_cases (G := fun b₂ a => entriesOfFn (termEntryFn (σ a) (c a) ![zbit b₁, zbit b₂]
      ![zbit (letterParity Prod.snd (s a) (emitSites (s a)).1),
        zbit (letterParity Prod.snd (s a) (emitSites (s a)).2)])) (fun b₂ => ?_) hx2
    refine bool_cases (G := fun b₃ a => entriesOfFn (termEntryFn (σ a) (c a) ![zbit b₁, zbit b₂]
      ![zbit b₃, zbit (letterParity Prod.snd (s a) (emitSites (s a)).2)])) (fun b₃ => ?_) hz1
    refine bool_cases (G := fun b₄ a => entriesOfFn (termEntryFn (σ a) (c a) ![zbit b₁, zbit b₂]
      ![zbit b₃, zbit b₄])) (fun b₄ => ?_) hz2
    exact polyRaw_entriesOfFn fun p q => polyRaw_termEntryFn hσ hc _ _ p q
  have hT : PolyRaw (fun a => [((emitSites (s a)).1, (emitSites (s a)).2,
      entriesOfFn (termEntryFn (σ a) (c a) (localX (s a)) (localZ (s a))))]) := by
    refine (PolyRaw.singleton (PolyRaw.pair hi (PolyRaw.pair hj hE))).congr fun a => ?_
    have hX : localX (s a) = ![zbit (letterParity Prod.fst (s a) (emitSites (s a)).1),
        zbit (letterParity Prod.fst (s a) (emitSites (s a)).2)] := by
      simp only [localX, letterAt_eq PauliLetter.xBit Prod.fst xBit_eq]
    have hZ : localZ (s a) = ![zbit (letterParity Prod.snd (s a) (emitSites (s a)).1),
        zbit (letterParity Prod.snd (s a) (emitSites (s a)).2)] := by
      simp only [localZ, letterAt_eq PauliLetter.zBit Prod.snd zBit_eq]
    rw [hX, hZ]
  have hnil : PolyRaw (fun a => decide (s a = [])) :=
    (eq2 (PolyStr.length hs) (PolyRaw.const 0)).congr fun a => by simp
  exact (ite_dec (P := fun a => s a = []) hnil (PolyRaw.const ([] : List LocalTerm)) hT).congr
    fun _ => rfl

theorem polyRat_emitScale {H : α → PauliHam} (hH : PolyHam H) :
    PolyRat (fun a => emitScale (H a)) :=
  (PolyRat.add (PolyRat.mul (PolyRat.const 8) (PolyHam.normBound hH)) (PolyRat.const 1)).congr
    fun _ => rfl

theorem polyRat_emitShift {H : α → PauliHam} (hH : PolyHam H) :
    PolyRat (fun a => emitShift (H a)) := by
  have hc := PolyRat.comp (α := α × (RatEnc × StringEnc)) PolyRaw.snd polyRat_coef
  have hnil : PolyRaw (fun p : α × (RatEnc × StringEnc) => decide ((decodeTerm p.2).2 = [])) :=
    (eq2 (PolyStr.length (PolyStr.comp PolyRaw.snd polyStr_str)) (PolyRaw.const 0)).congr
      fun a => by simp
  exact (PolyHam.sum (g := fun _ t => if t.2 = [] then -t.1 else |t.1|) hH
    (PolyRat.ite_dec (P := fun p : α × (RatEnc × StringEnc) => (decodeTerm p.2).2 = []) hnil
      (PolyRat.neg hc) (PolyRat.abs hc))).congr fun _ => rfl

/-- **The emission is polynomial-time.** If $H$ is raw polynomial-time on canonical encodings,
then so is the list of emitted two-local terms, entry for entry.

Source: derived here. -/
theorem polyRaw_emit {H : α → PauliHam} (hH : PolyHam H) : PolyRaw (fun a => emit (H a)) := by
  have hin : PolyRaw (fun p : α × (RatEnc × StringEnc) =>
      emitTerm (emitScale (H p.1)) ((decodeTerm p.2).1, (decodeTerm p.2).2)) :=
    polyRaw_emitTerm (PolyRat.comp PolyRaw.fst (polyRat_emitScale hH))
      (PolyRat.comp PolyRaw.snd polyRat_coef) (PolyStr.comp PolyRaw.snd polyStr_str)
  refine (PolyRaw.listFlatMap (h := fun a => encHam (H a))
    (f := fun a e => emitTerm (emitScale (H a)) ((decodeTerm e).1, (decodeTerm e).2)) hH
    hin).congr fun a => ?_
  simp only [encHam, List.flatMap_map, decodeTerm_encTerm]
  rfl

end Stages

end Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime
