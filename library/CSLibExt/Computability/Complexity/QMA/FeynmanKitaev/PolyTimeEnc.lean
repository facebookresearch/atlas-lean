/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PauliForm
public import CSLibExt.Computability.Complexity.PolynomialEncoding.RatEncArith
public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.PolyTimeHam

/-!
# The Pauli form of the Feynman–Kitaev Hamiltonian on encoded rationals

The Pauli expansion of the Feynman–Kitaev Hamiltonian (`PauliForm.fkPauliTerms`) has rational
coefficients, computed by arithmetic in $\mathbb{Q}$, which reduces every intermediate result to
lowest terms. This file gives a second definition of the same list that only uses operations on
encoded data, and proves that the two lists are equal.

* A coefficient is an encoded rational $(s, p, q)$, read as $\pm p / q$, computed with the
  arithmetic of encoded rationals, which never reduces fractions. Every computed coefficient has
  $q \ne 0$, so it is zero exactly when $p = 0$, and the terms with zero coefficient are dropped
  by testing $p$.
* Pauli strings and Hamiltonians are encoded as in the locality reduction
  (`LocalityReduction.PolyTimeHam`): a letter by its pair of bits $(x, z)$, with $X = (1, 0)$,
  $Y = (1, 1)$ and $Z = (0, 1)$.
* The local operators of the terms are built entrywise from encoded rationals by the same
  constructions as their rational counterparts (Kronecker products, sums, differences, rational
  multiples, conjugate transposes), and every coefficient is computed by the same formula as
  `PauliForm.localCoeff`, as a sum over the list of bit vectors.
* The input terms run over the input bits with their positions, the ancilla and clock terms over
  bounded ranges of numbers, and the propagation terms over the gates with their positions.

The main result `decodeHam_fkPauliTermsEnc` says that decoding the encoded list (each coefficient
to its rational value, each letter code to its letter) gives literally the list `fkPauliTerms`,
for all inputs, without hypotheses.

## References

* A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, American
  Mathematical Society, 2002, Section 14.4.
* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180, Section 2.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev.PolyTime

set_option autoImplicit false

open scoped Matrix BigOperators
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
open Cslib.Complexity.PolynomialEncoding.RatEncArith
open Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime (StringEnc PauliHamEnc letterDecode
  decodeString decodeHam decodeTerm)

/-! ## Encoded rationals -/

/-- **The encoding of zero.** The triple $(\mathrm{false}, 0, 1)$. -/
def zeroEnc : RatEnc := (false, 0, 1)

/-- **The encoding of one.** The triple $(\mathrm{false}, 1, 1)$. -/
def oneEnc : RatEnc := (false, 1, 1)

/-- **The encoding of one half.** The triple $(\mathrm{false}, 1, 2)$. -/
def halfC : RatEnc := (false, 1, 2)

theorem toRat_zeroEnc : toRat zeroEnc = 0 := by simp [toRat, zeroEnc]

theorem toRat_oneEnc : toRat oneEnc = 1 := by simp [toRat, oneEnc]

theorem toRat_halfC : toRat halfC = 1 / 2 := by simp [toRat, halfC]

/-- **An encoding with a nonzero denominator is zero exactly when its numerator is.** -/
theorem toRat_eq_zero_iff {r : RatEnc} (h : r.2.2 ≠ 0) : toRat r = 0 ↔ r.2.1 = 0 := by
  obtain ⟨s, p, q⟩ := r
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast h
  unfold toRat
  cases s <;> simp [hq]

/-- **Sum of a list of encoded rationals**, by repeated addition starting from $0$. -/
def sumEnc (l : List RatEnc) : RatEnc := l.foldr ratEncAdd zeroEnc

theorem toRat_sumEnc (l : List RatEnc) : toRat (sumEnc l) = (l.map toRat).sum := by
  induction l with
  | nil => exact toRat_zeroEnc
  | cons r l ih =>
    change toRat (ratEncAdd r (sumEnc l)) = _
    rw [toRat_ratEncAdd, ih, List.map_cons, List.sum_cons]

theorem sumEnc_den_ne_zero (l : List RatEnc) : (sumEnc l).2.2 ≠ 0 := by
  cases l with
  | nil => simp [sumEnc, zeroEnc]
  | cons r l => exact ratEncAdd_den_ne_zero r _

/-- **Division by $2^k$.** The denominator times $2^k$. -/
def scaleEnc (k : ℕ) (r : RatEnc) : RatEnc := (r.1, r.2.1, r.2.2 * 2 ^ k)

theorem toRat_scaleEnc (k : ℕ) (r : RatEnc) : toRat (scaleEnc k r) = toRat r / 2 ^ k := by
  unfold toRat scaleEnc
  push_cast
  rw [div_div]

/-- **Real part of $i^w z$ for an encoded Gaussian rational $z$.** -/
def phaseEnc (w : ℕ) (z : RatEnc × RatEnc) : RatEnc :=
  if w % 4 = 0 then z.1 else if w % 4 = 1 then ratEncNeg z.2
  else if w % 4 = 2 then ratEncNeg z.1 else z.2

theorem toRat_phaseEnc (w : ℕ) (z : RatEnc × RatEnc) :
    toRat (phaseEnc w z) = iPowRe w (toRat z.1) (toRat z.2) := by
  unfold phaseEnc iPowRe
  split_ifs <;> simp [toRat_ratEncNeg]

/-- **Sign $(-1)^n$ applied to an encoded rational.** -/
def signEnc (n : ℕ) (r : RatEnc) : RatEnc := if n % 2 = 1 then ratEncNeg r else r

theorem toRat_signEnc (n : ℕ) (r : RatEnc) : toRat (signEnc n r) = (-1 : ℚ) ^ n * toRat r := by
  unfold signEnc
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, ite_eq_right (by rw [Nat.even_iff.mp h]; decide), one_mul]
  · rw [h.neg_one_pow, ite_eq_left (Nat.odd_iff.mp h), toRat_ratEncNeg, neg_one_mul]

/-! ## Encoded local operators -/

/-- **Local operator with encoded Gaussian-rational entries.** A $k$-qubit operator given by an
encoded rational for the real part and one for the imaginary part of each entry. -/
abbrev GaussEnc (k : ℕ) := (Fin k → ZMod 2) → (Fin k → ZMod 2) → RatEnc × RatEnc

/-- **Decoding an encoded operator.** The Gaussian-rational operator of the decoded entries. -/
def decodeG {k : ℕ} (E : GaussEnc k) : GaussLocal k :=
  fun y z => (toRat (E y z).1, toRat (E y z).2)

/-- **Encoded identity operator.** -/
def oneE (k : ℕ) : GaussEnc k := fun y z => if y = z then (oneEnc, zeroEnc) else (zeroEnc, zeroEnc)

/-- **Encoded outer product of bit patterns.** -/
def outerE {k : ℕ} (p q : Fin k → ZMod 2) : GaussEnc k :=
  fun y z => if y = p ∧ z = q then (oneEnc, zeroEnc) else (zeroEnc, zeroEnc)

/-- **Encoded Kronecker product.** -/
def kronE {k l : ℕ} (E : GaussEnc k) (F : GaussEnc l) : GaussEnc (k + l) :=
  fun y z => gaussMul (E (fun i => y (Fin.castAdd l i)) (fun i => z (Fin.castAdd l i)))
    (F (fun j => y (Fin.natAdd k j)) (fun j => z (Fin.natAdd k j)))

/-- **Encoded sum of operators.** -/
def addE {k : ℕ} (E F : GaussEnc k) : GaussEnc k := fun y z => gaussAdd (E y z) (F y z)

/-- **Encoded difference of operators.** -/
def subE {k : ℕ} (E F : GaussEnc k) : GaussEnc k :=
  fun y z => (ratEncSub (E y z).1 (F y z).1, ratEncSub (E y z).2 (F y z).2)

/-- **Encoded rational multiple of an operator.** -/
def smulE {k : ℕ} (c : RatEnc) (E : GaussEnc k) : GaussEnc k :=
  fun y z => (ratEncMul c (E y z).1, ratEncMul c (E y z).2)

/-- **Encoded conjugate transpose.** -/
def conjTE {k : ℕ} (E : GaussEnc k) : GaussEnc k := fun y z => gaussConj (E z y)

/-- **Encoded operator of a gate.** The encoded entries of the gate. -/
def gateE (g : QGate) : GaussEnc 2 := gateEntry g

/-- **Encoded local transition operator.** -/
def transitionE {l : ℕ} (U : GaussEnc 2) (p p' : Fin l → ZMod 2) : GaussEnc (2 + l) :=
  smulE halfC (subE (subE (kronE (oneE 2) (addE (outerE p p) (outerE p' p')))
    (kronE U (outerE p p'))) (kronE (conjTE U) (outerE p' p)))

/-- **Encoded clock penalty operator.** -/
def clockE : GaussEnc (0 + 2) := kronE (oneE 0) (outerE ![0, 1] ![0, 1])

/-- **Encoded input operator.** -/
def inputE (b : Bool) : GaussEnc (1 + 1) :=
  kronE (outerE ![if b then 0 else 1] ![if b then 0 else 1]) (outerE ![0] ![0])

/-- **Encoded output operator.** -/
def outputE : GaussEnc (1 + 1) := kronE (outerE ![0] ![0]) (outerE ![1] ![1])

theorem decodeG_oneE (k : ℕ) : decodeG (oneE k) = oneG k := by
  funext y z
  by_cases h : y = z <;> simp [decodeG, oneE, oneG, h, toRat_oneEnc, toRat_zeroEnc]

theorem decodeG_outerE {k : ℕ} (p q : Fin k → ZMod 2) : decodeG (outerE p q) = outerG p q := by
  funext y z
  by_cases h : y = p ∧ z = q
  · simp only [decodeG, outerE, outerG, ite_eq_left h, toRat_oneEnc, toRat_zeroEnc]
  · simp only [decodeG, outerE, outerG, ite_eq_right h, toRat_zeroEnc]

theorem decodeG_kronE {k l : ℕ} (E : GaussEnc k) (F : GaussEnc l) :
    decodeG (kronE E F) = kronG (decodeG E) (decodeG F) := by
  funext y z
  simp only [decodeG, kronE, kronG, gMul, gaussMul, toRat_ratEncSub, toRat_ratEncAdd,
    toRat_ratEncMul]

theorem decodeG_addE {k : ℕ} (E F : GaussEnc k) :
    decodeG (addE E F) = addG (decodeG E) (decodeG F) := by
  funext y z
  simp only [decodeG, addE, addG, gaussAdd, toRat_ratEncAdd, Prod.mk_add_mk]

theorem decodeG_subE {k : ℕ} (E F : GaussEnc k) :
    decodeG (subE E F) = subG (decodeG E) (decodeG F) := by
  funext y z
  simp only [decodeG, subE, subG, toRat_ratEncSub, Prod.mk_sub_mk]

theorem decodeG_smulE {k : ℕ} (c : RatEnc) (E : GaussEnc k) :
    decodeG (smulE c E) = smulG (toRat c) (decodeG E) := by
  funext y z
  simp only [decodeG, smulE, smulG, toRat_ratEncMul]

theorem decodeG_conjTE {k : ℕ} (E : GaussEnc k) : decodeG (conjTE E) = conjTG (decodeG E) := by
  funext y z
  simp only [decodeG, conjTE, conjTG, gaussConj, toRat_ratEncNeg]

theorem decodeG_gateE (g : QGate) : decodeG (gateE g) = gateG g := rfl

theorem decodeG_transitionE {l : ℕ} (U : GaussEnc 2) (p p' : Fin l → ZMod 2) :
    decodeG (transitionE U p p') = transitionG (decodeG U) p p' := by
  simp only [transitionE, transitionG, decodeG_smulE, decodeG_subE, decodeG_kronE, decodeG_oneE,
    decodeG_addE, decodeG_outerE, decodeG_conjTE, toRat_halfC]

theorem decodeG_clockE : decodeG clockE = clockG := by
  simp only [clockE, clockG, decodeG_kronE, decodeG_oneE, decodeG_outerE]

theorem decodeG_inputE (b : Bool) : decodeG (inputE b) = inputG b := by
  simp only [inputE, inputG, decodeG_kronE, decodeG_outerE]

theorem decodeG_outputE : decodeG outputE = outputG := by
  simp only [outputE, outputG, decodeG_kronE, decodeG_outerE]

/-! ## Encoded Pauli coefficients -/

/-- **Encoded Pauli coefficient.** For an encoded $k$-qubit operator $M$ and a label $(a, b)$,
the encoded rational
$$2^{-k} \sum_y (-1)^{b \cdot y} \operatorname{Re}\bigl(i^{w} M_{y, y + a}\bigr),
\qquad w = \textstyle\sum_i a_i b_i,$$
summed over the list of bit vectors $y$ with the arithmetic of encoded rationals. -/
def localCoeffEnc {k : ℕ} (E : GaussEnc k) (a b : Fin k → ZMod 2) : RatEnc :=
  scaleEnc k (sumEnc ((bitVecs k).map fun y =>
    signEnc (b ⬝ᵥ y).val (phaseEnc (∑ i, (a i).val * (b i).val) (E y (y + a)))))

/-- **The encoded coefficient encodes the rational coefficient.** -/
theorem toRat_localCoeffEnc {k : ℕ} (E : GaussEnc k) (a b : Fin k → ZMod 2) :
    toRat (localCoeffEnc E a b) = localCoeff (decodeG E) a b := by
  rw [localCoeffEnc, toRat_scaleEnc, toRat_sumEnc, List.map_map, localCoeff,
    ← sum_map_bitVecs]
  congr 2
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply, toRat_signEnc, toRat_phaseEnc, decodeG]

theorem localCoeffEnc_den_ne_zero {k : ℕ} (E : GaussEnc k) (a b : Fin k → ZMod 2) :
    (localCoeffEnc E a b).2.2 ≠ 0 :=
  mul_ne_zero (sumEnc_den_ne_zero _) (pow_ne_zero _ two_ne_zero)

/-! ## Encoded Pauli strings and Hamiltonians -/

theorem decodeHam_append (H H' : PauliHamEnc) :
    decodeHam (H ++ H') = decodeHam H ++ decodeHam H' :=
  List.map_append

theorem decodeHam_flatMap {α : Type} (l : List α) (f : α → PauliHamEnc) :
    decodeHam (l.flatMap f) = l.flatMap fun a => decodeHam (f a) :=
  List.map_flatMap

/-- **Encoded letter of a label coordinate.** For addresses listed in $L$, a label $(a, b)$ and
a coordinate $i$: nothing when $(a_i, b_i) = (0, 0)$, and otherwise the $i$-th address with the
bit pair $(a_i, b_i)$. -/
def letterEnc {k : ℕ} (L : List ℕ) (a b : Fin k → ZMod 2) (i : Fin k) : StringEnc :=
  if a i = 0 ∧ b i = 0 then [] else [(L.getD i.val 0, (decide (a i = 1), decide (b i = 1)))]

/-- **Encoded string of a label.** -/
def labelStringEnc {k : ℕ} (L : List ℕ) (a b : Fin k → ZMod 2) : StringEnc :=
  (List.finRange k).flatMap (letterEnc L a b)

theorem decodeString_letter (n : ℕ) (u v : ZMod 2) :
    decodeString (if u = 0 ∧ v = 0 then [] else [(n, (decide (u = 1), decide (v = 1)))]) =
      ((letterOf u v).map fun l => (n, l)).toList := by
  fin_cases u <;> fin_cases v <;> rfl

/-- **The encoded string of a label decodes to the string of the label**, for addresses listed in
$L$. -/
theorem decodeString_labelStringEnc {k : ℕ} {addr : Fin k → ℕ} {L : List ℕ}
    (h : ∀ i, addr i = L.getD i.val 0) (a b : Fin k → ZMod 2) :
    decodeString (labelStringEnc L a b) = labelString addr a b := by
  unfold labelStringEnc labelString
  rw [List.filterMap_eq_flatMap_toList]
  unfold decodeString
  rw [List.map_flatMap]
  congr 1
  funext i
  rw [h i]
  exact decodeString_letter _ _ _

/-- **Row of a label.** The pair of a coefficient and a string, dropped when the numerator of the
coefficient is $0$. -/
def termRow (c : RatEnc) (s : StringEnc) : PauliHamEnc := if c.2.1 = 0 then [] else [(c, s)]

/-- **Encoded Pauli Hamiltonian of an embedded operator.** For addresses listed in $L$ and an
encoded $k$-qubit operator, the rows of all labels, in the order of the labels. -/
def localPauliHamEnc {k : ℕ} (L : List ℕ) (E : GaussEnc k) : PauliHamEnc :=
  (labelPairs k).flatMap fun p => termRow (localCoeffEnc E p.1 p.2) (labelStringEnc L p.1 p.2)

/-- **The encoded Pauli Hamiltonian of an embedded operator decodes to its Pauli Hamiltonian.**
For addresses listed in $L$, decoding the encoded list of an encoded operator $M$ gives the list
of the decoded operator, including the omission of the labels with zero coefficient. -/
theorem decodeHam_localPauliHamEnc {k : ℕ} {addr : Fin k → ℕ} {L : List ℕ}
    (h : ∀ i, addr i = L.getD i.val 0) (E : GaussEnc k) :
    decodeHam (localPauliHamEnc L E) = localPauliHam addr (decodeG E) := by
  unfold localPauliHamEnc localPauliHam
  rw [List.filterMap_eq_flatMap_toList, decodeHam_flatMap]
  congr 1
  funext p
  have hc := toRat_localCoeffEnc E p.1 p.2
  have hd := localCoeffEnc_den_ne_zero E p.1 p.2
  unfold termRow
  by_cases h0 : (localCoeffEnc E p.1 p.2).2.1 = 0
  · have h1 : localCoeff (decodeG E) p.1 p.2 = 0 := by rw [← hc, toRat_eq_zero_iff hd]; exact h0
    rw [ite_eq_left h0, ite_eq_left h1]
    rfl
  · have h1 : localCoeff (decodeG E) p.1 p.2 ≠ 0 := by
      rw [← hc]
      exact fun h' => h0 ((toRat_eq_zero_iff hd).mp h')
    rw [ite_eq_right h0, ite_eq_right h1]
    simp only [decodeHam, decodeTerm, List.map_cons, List.map_nil, Option.toList_some, hc,
      decodeString_labelStringEnc h]

/-! ## Addresses -/

theorem prodAddr_getD_one_one (N q c : ℕ) (i : Fin (1 + 1)) :
    prodAddr N ![q] ![c] i = [q, N + c].getD i.val 0 := by
  fin_cases i <;> rfl

theorem prodAddr_getD_clock (N r : ℕ) (i : Fin (0 + 2)) :
    prodAddr N (![] : Fin 0 → ℕ) ![r, r + 1] i = [N + r, N + (r + 1)].getD i.val 0 := by
  fin_cases i <;> rfl

theorem prodAddr_getD_gate (N : ℕ) (g : QGate) (w : List ℕ) (i : Fin (2 + w.length)) :
    prodAddr N (gateAddr g) w.get i = ([g.1, g.2.1] ++ w.map (N + ·)).getD i.val 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [prodAddr, Fin.append_left]
    fin_cases j <;> rfl
  · rw [prodAddr, Fin.append_right]
    simp only [Fin.val_natAdd]
    rw [show 2 + (j : ℕ) = (j : ℕ) + 1 + 1 by omega]
    simp [List.getD_eq_getElem?_getD]

/-! ## The terms -/

/-- **Encoded propagation term for a clock window.** For $N$ system qubits, a gate $g$, clock
window qubits $w$ and two window patterns $p$, $p'$ of length $l$, the encoded Pauli Hamiltonian
of the encoded transition operator of $g$ embedded at the gate qubits and at $N + w$. -/
def propEncL (N l : ℕ) (w : List ℕ) (p p' : Fin l → ZMod 2) (g : QGate) : PauliHamEnc :=
  localPauliHamEnc (k := 2 + l) ([g.1, g.2.1] ++ w.map (N + ·)) (transitionE (gateE g) p p')

/-- **Encoded propagation term.** The encoded Pauli Hamiltonian of the propagation term of a gate
at time $t$, for $N$ system qubits and $T$ clock qubits. -/
def propTermEnc (N T t : ℕ) (g : QGate) : PauliHamEnc :=
  propEncL N (clockWindow T t).length (clockWindow T t) (clockPattern T t t)
    (clockPattern T t (t - 1)) g

/-- **Encoded input term** of an input bit $b$ at qubit $q$, for $N$ system qubits. -/
def inputAt (N : ℕ) (bq : Bool × ℕ) : PauliHamEnc := localPauliHamEnc [bq.2, N + 0] (inputE bq.1)

/-- **Encoded input term of an ancilla** at qubit $\mathit{base} + j$, for $N$ system qubits. -/
def ancillaAt (N base j : ℕ) : PauliHamEnc := localPauliHamEnc [base + j, N + 0] (inputE false)

/-- **Encoded output term**, for $N$ system qubits and $T$ clock qubits. -/
def outputEnc (N T : ℕ) : PauliHamEnc := localPauliHamEnc [0, N + (T - 1)] outputE

/-- **Encoded clock penalty term** on the clock qubits $r$ and $r + 1$, for $N$ system qubits. -/
def clockAt (N r : ℕ) : PauliHamEnc := localPauliHamEnc [N + r, N + (r + 1)] clockE

/-- **Encoded propagation term of a gate with its position** $i$, at time $i + 1$. -/
def propAt (N T : ℕ) (gi : QGate × ℕ) : PauliHamEnc := propTermEnc N T (gi.2 + 1) gi.1

/-- **Encoded Pauli expansion of the Feynman–Kitaev Hamiltonian.** For an input $x$, a witness
register of $m$ qubits, $a$ ancilla qubits and a gate list on $N = |x| + m + a$ system qubits, the
list of pairs (encoded rational coefficient, encoded Pauli string) of the input, output, clock and
propagation terms, computed from the encoded gate entries with the arithmetic of encoded
rationals. -/
def fkPauliTermsEnc (x : List Bool) (m a : ℕ) (gs : List QGate) : PauliHamEnc :=
  (x.zipIdx.flatMap (inputAt (x.length + m + a)) ++
      (List.range a).flatMap (ancillaAt (x.length + m + a) (x.length + m))) ++
    outputEnc (x.length + m + a) gs.length ++
    (List.range (gs.length - 1)).flatMap (clockAt (x.length + m + a)) ++
    gs.zipIdx.flatMap (propAt (x.length + m + a) gs.length)

theorem decodeHam_inputAt (N : ℕ) (bq : Bool × ℕ) :
    decodeHam (inputAt N bq) = localPauliHam (prodAddr N ![bq.2] ![0]) (inputG bq.1) := by
  rw [inputAt, decodeHam_localPauliHamEnc (prodAddr_getD_one_one N bq.2 0), decodeG_inputE]

theorem decodeHam_ancillaAt (N base j : ℕ) :
    decodeHam (ancillaAt N base j) =
      localPauliHam (prodAddr N ![base + j] ![0]) (inputG false) := by
  rw [ancillaAt, decodeHam_localPauliHamEnc (prodAddr_getD_one_one N (base + j) 0),
    decodeG_inputE]

theorem decodeHam_outputEnc (N T : ℕ) :
    decodeHam (outputEnc N T) = outputPauli N T := by
  rw [outputEnc, decodeHam_localPauliHamEnc (prodAddr_getD_one_one N 0 (T - 1)), decodeG_outputE]
  rfl

theorem decodeHam_clockAt (N r : ℕ) :
    decodeHam (clockAt N r) =
      localPauliHam (prodAddr N (![] : Fin 0 → ℕ) ![r, r + 1]) clockG := by
  rw [clockAt, decodeHam_localPauliHamEnc (prodAddr_getD_clock N r), decodeG_clockE]

/-- **The encoded propagation term decodes to the propagation term**, for every time $t$. -/
theorem decodeHam_propTermEnc (N T t : ℕ) (g : QGate) :
    decodeHam (propTermEnc N T t g) =
      localPauliHam (prodAddr N (gateAddr g) (windowAddr T t)) (propG T t g) := by
  unfold propTermEnc propEncL
  rw [decodeHam_localPauliHamEnc (prodAddr_getD_gate N g (clockWindow T t)),
    decodeG_transitionE]
  rfl

theorem decodeHam_propAt (N T : ℕ) (gi : QGate × ℕ) :
    decodeHam (propAt N T gi) = localPauliHam (prodAddr N (gateAddr gi.1)
      (windowAddr T (gi.2 + 1))) (propG T (gi.2 + 1) gi.1) :=
  decodeHam_propTermEnc N T (gi.2 + 1) gi.1

-- Lists with positions as maps over the positions.
theorem zipIdx_eq_map_finRange {β : Type} (l : List β) :
    l.zipIdx = (List.finRange l.length).map (fun i => (l[i], i.val)) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getElem_zipIdx]

theorem range_eq_map_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  simp

/-- **The encoded Pauli expansion decodes to the Pauli expansion.** For every input $x$, witness
size $m$, ancilla count $a$ and gate list, decoding the encoded list (every coefficient to the
rational number it encodes, every letter code to its letter) gives exactly the list of weighted
Pauli strings of the Feynman–Kitaev Hamiltonian, term by term and in the same order.

Source: A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4. -/
theorem decodeHam_fkPauliTermsEnc (x : List Bool) (m a : ℕ) (gs : List QGate) :
    decodeHam (fkPauliTermsEnc x m a gs) = fkPauliTerms x m a gs := by
  unfold fkPauliTermsEnc fkPauliTerms inputPauli clockPauli propPauli
  simp only [decodeHam_append, decodeHam_flatMap, decodeHam_outputEnc]
  rw [zipIdx_eq_map_finRange x, zipIdx_eq_map_finRange gs, range_eq_map_finRange a,
    range_eq_map_finRange (gs.length - 1)]
  simp only [List.flatMap_map, decodeHam_inputAt, decodeHam_ancillaAt, decodeHam_clockAt,
    decodeHam_propAt]

end Cslib.Complexity.Classes.QMA.FeynmanKitaev.PolyTime
