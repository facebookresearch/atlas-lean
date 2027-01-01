/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Hardness.Assembly
public import CSLibExt.Complexity.KeyTheorems.QMAErrorReduction
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
public import CSLibExt.Computability.Complexity.QMA.KFoldPolyTime
public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PolyTime
public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.PolyTime
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The pieces of the QMA-hardness map are polynomial-time

The hardness map of `Hardness.Assembly` sends an input $x$ to the bitstring encoding of a 2-local
Hamiltonian instance built in five steps from verifier data. This file proves that every value the
map computes is raw polynomial-time in $x$, for the encodings in which the map composes them
(natural numbers in binary, rationals in lowest terms, lists framed element by element), and
assembles them.

* `VerifierData.polyRaw_copies`, `VerifierData.polyRaw_threshold`, `VerifierData.polyRaw_ampWit`,
  `VerifierData.polyRaw_ampAnc`: the copy count, the acceptance threshold, the witness length and
  the ancilla count of the amplified verifier; `VerifierData.copies_le` and
  `VerifierData.ampAnc_le` bound the copy and ancilla counts by explicit polynomials, and
  `VerifierData.polyRaw_ampAncUnary` writes the ancilla count in unary.
* `VerifierData.polyRaw_ampGates`: the gates of the amplified verifier, for a polynomial-time gate
  generator; `VerifierData.polyRaw_fkQubits` and `VerifierData.polyRaw_fkHamEnc`: the number of
  qubits and the encoded Pauli expansion of its Feynman–Kitaev Hamiltonian.
* `polyRaw_two_pow`, `polyRat_gapLow`, `polyRat_gapHigh`: powers of two with polynomially bounded
  exponents and the thresholds $A(T, P)$ and $B(T, P)$; `VerifierData.polyRat_lowThreshold`,
  `VerifierData.polyRat_highThreshold` and `VerifierData.polyRat_accuracy` for the amplified
  verifier.
* `polyRaw_natCeil`, `polyRaw_padCount`: ceilings of rationals and the number of zero terms;
  `polyRaw_replicate` and `polyRaw_zeroTerms`: the list of zero terms, under a polynomial bound
  on their number.
* `IsPolyTimeReducer` is the property, for a locality reducer, that its four outputs are raw
  polynomial-time whenever its inputs are, with the Hamiltonian given by an encoded Pauli
  expansion; `isPolyTimeReducer_reduce` proves it for the locality reduction of
  `LocalityReduction.Pipeline`.
* `isPolyTime_hardRedWith_of`: for a polynomial-time locality reducer, a polynomial-time gate
  generator and a polynomial bound on the number of zero terms, the hardness map is
  polynomial-time.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097
(arXiv:quant-ph/0406180), Sections 2, 5 and 6.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
open Cslib.Complexity.Classes.QMA.LocalityReduction (PauliHam)
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatNormalize
open Cslib.Complexity.Classes.QuantumGates (ratEncOfRat)
open MetaMathlibExt.TM2Composition (eval_mono)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (pcomp)

/-! ## Generic pieces -/

section Generic

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- **Powers of two with a polynomially bounded exponent.** If $t : \alpha \to \mathbb{N}$ is raw
polynomial-time and $t(a) \le r(|e(a)|)$ for a polynomial $r$, where $e$ is the canonical
bitstring encoding, then $a \mapsto 2^{t(a)}$, written in binary, is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_two_pow {t : α → ℕ} (ht : PolyRaw t) (r : Polynomial ℕ)
    (hr : ∀ a, t a ≤ r.eval (bitEncode a).length) : PolyRaw (fun a => 2 ^ t a) :=
  (pcomp (PolyRaw.lnTwoApprox ht r hr) PolyRaw.fst).congr fun a => (lnTwoApprox_spec (t a)).1

/-- **The yes-threshold is polynomial-time.** If $T$ and $a \mapsto 2^{P(a)}$ are raw
polynomial-time maps to $\mathbb{N}$, then $a \mapsto A(T(a), P(a)) = 2^{-P(a)} / (T(a) + 1)$ is
raw polynomial-time on canonical encodings of rationals.

Source: derived here. -/
theorem polyRat_gapLow {T P : α → ℕ} (hT : PolyRaw T) (hP : PolyRaw (fun a => 2 ^ P a)) :
    PolyRat (fun a => gapLow (T a) (P a)) :=
  (PolyRat.div (PolyRat.inv (PolyRat.natCast hP))
    (PolyRat.add (PolyRat.natCast hT) (PolyRat.const 1))).congr fun a => by
      simp [gapLow]

/-- **The no-threshold is polynomial-time.** If $T$ and $a \mapsto 2^{P(a)}$ are raw
polynomial-time maps to $\mathbb{N}$, then
$a \mapsto B(T(a), P(a)) = (1 - 2^{-P(a)}) / (8 (T(a) + 1)^3)$ is raw polynomial-time on canonical
encodings of rationals.

Source: derived here. -/
theorem polyRat_gapHigh {T P : α → ℕ} (hT : PolyRaw T) (hP : PolyRaw (fun a => 2 ^ P a)) :
    PolyRat (fun a => gapHigh (T a) (P a)) :=
  (PolyRat.div (PolyRat.sub (PolyRat.const 1) (PolyRat.inv (PolyRat.natCast hP)))
    (PolyRat.mul (PolyRat.const 8)
      (PolyRat.pow (PolyRat.add (PolyRat.natCast hT) (PolyRat.const 1)) 3))).congr fun a => by
      simp [gapHigh]

-- The ceiling of a quotient of natural numbers.
private theorem natCeil_div (m n : ℕ) (hn : 0 < n) : ⌈(m : ℚ) / n⌉₊ = (m + n - 1) / n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hnq]
    have h1 := Nat.div_add_mod (m + n - 1) n
    have h2 := Nat.mod_lt (m + n - 1) hn
    have : m ≤ (m + n - 1) / n * n := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Nat.zero_le _
      · rw [Nat.mul_comm]; omega
    exact_mod_cast this
  · rw [Nat.div_le_iff_le_mul_add_pred hn]
    have h := Nat.le_ceil ((m : ℚ) / n)
    rw [div_le_iff₀ hnq] at h
    have : m ≤ ⌈(m : ℚ) / n⌉₊ * n := by exact_mod_cast h
    rw [Nat.mul_comm] at this
    omega

/-- **The ceiling of a rational from its reduced form.** For $q \ge 0$ in lowest terms $p/d$,
$\lceil q \rceil = \lfloor (p + d - 1)/d \rfloor$, and $\lceil q \rceil = 0$ for $q < 0$. -/
theorem natCeil_eq_ite (q : ℚ) :
    ⌈q⌉₊ = if 0 ≤ q then (q.num.natAbs + q.den - 1) / q.den else 0 := by
  split_ifs with h
  · have hq : q = (q.num.natAbs : ℚ) / q.den := by
      conv_lhs => rw [← Rat.num_div_den q]
      have h0 : (0 : ℚ) ≤ (q.num : ℚ) := by exact_mod_cast Rat.num_nonneg.mpr h
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg h0]
    rw [congrArg (fun r : ℚ => ⌈r⌉₊) hq]
    exact natCeil_div _ _ q.den_pos
  · exact Nat.ceil_eq_zero.mpr (le_of_lt (not_le.mp h))

/-- **Ceilings of rationals are polynomial-time.** If $g$ is raw polynomial-time on canonical
encodings of rationals, then $a \mapsto \lceil g(a) \rceil$ (as a natural number, $0$ for
negative values), written in binary, is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_natCeil {g : α → ℚ} (hg : PolyRat g) : PolyRaw (fun a => ⌈g a⌉₊) :=
  (PolyRaw.ite (PolyRat.nonneg hg)
    (PolyRaw.natDiv (PolyRaw.natSub (PolyRaw.natAdd (PolyRat.num hg) (PolyRat.den hg))
      (PolyRaw.const 1)) (PolyRat.den hg))
    (PolyRaw.const 0)).congr fun a => by
      rw [natCeil_eq_ite]
      by_cases h : 0 ≤ g a <;> simp [h]

/-- **The number of zero terms is polynomial-time.** If $g$ is raw polynomial-time on canonical
encodings of rationals, then $a \mapsto \lceil 1/g(a) \rceil$, written in binary, is raw
polynomial-time.

Source: derived here. -/
theorem polyRaw_padCount {g : α → ℚ} (hg : PolyRat g) : PolyRaw (fun a => padCount (g a)) :=
  (polyRaw_natCeil (PolyRat.inv hg)).congr fun _ => rfl

/-- **Replicated lists are polynomial-time.** If $k : \alpha \to \mathbb{N}$ is raw
polynomial-time and $k(a) \le r(|e(a)|)$ for a polynomial $r$, then for every $b$ the list of
$k(a)$ copies of $b$ is raw polynomial-time in $a$. Some such bound is needed, since $k(a)$ is
written in binary.

Source: derived here. -/
theorem polyRaw_replicate {k : α → ℕ} (hk : PolyRaw k) (r : Polynomial ℕ)
    (hr : ∀ a, k a ≤ r.eval (bitEncode a).length) (b : β) :
    PolyRaw (fun a => List.replicate (k a) b) :=
  (PolyRaw.listMap (h := fun a => List.range (k a)) (f := fun _ _ => b) (PolyRaw.range hk r hr)
    (PolyRaw.const b)).congr fun a => by simp

/-- **Polynomial-time maps to encodings.** If $f$ from bit strings is raw polynomial-time, then
the map sending $x$ to the bitstring encoding of $f(x)$ is polynomial-time.

Source: derived here. -/
theorem isPolyTime_bitEncode {f : List Bool → β} (hf : PolyRaw f) :
    IsPolyTime (fun x => bitEncode (f x)) := by
  have he : PolyRaw (fun b : β => bitEncode b) := ⟨bitEncode, polyEncode, fun _ => rfl⟩
  exact (pcomp hf he).isPolyTime

end Generic

-- On bit strings, a polynomial in the length is at most the polynomial in the encoded length.
private theorem eval_le_encode (r : Polynomial ℕ) (x : List Bool) :
    r.eval x.length ≤ r.eval (bitEncode x).length :=
  eval_mono r (PolyRaw.length_le_encode_list x)

/-! ## The amplified verifier -/

namespace VerifierData

variable (V : VerifierData)

/-- **Bound on the number of copies.** The polynomial $18 (p + 1)$ for the error exponent $p$. -/
noncomputable def copiesPoly : Polynomial ℕ := Polynomial.C 18 * (V.exponent + 1)

/-- **Bound on the ancilla count of the amplified verifier.** For the copy bound $K$ and the
ancilla polynomial $a'$ with two extra qubits, the polynomial $K (X + a') + K + 2$. -/
noncomputable def ampAncPoly : Polynomial ℕ :=
  V.copiesPoly * (Polynomial.X + V.padAnc) + V.copiesPoly + Polynomial.C 2

/-- **The number of copies is polynomially bounded**: $k(n) \le 18 (p(n) + 1)$. -/
theorem copies_le (n : ℕ) : V.copies n ≤ V.copiesPoly.eval n := by
  have h := parallelRepetitionCount_le V.exponent (Polynomial.C 3) n
  have he : V.copiesPoly.eval n =
      2 * (Polynomial.C 3 : Polynomial ℕ).eval n ^ 2 * (V.exponent.eval n + 1) := by
    simp [copiesPoly]
  exact h.trans he.ge

/-- **The ancilla count of the amplified verifier is polynomially bounded.** -/
theorem ampAnc_le (n : ℕ) : V.ampAnc n ≤ V.ampAncPoly.eval n := by
  have hk := V.copies_le n
  have hm := Nat.mul_le_mul_right (n + V.padAnc.eval n) hk
  simp only [ampAnc, kfoldAncilla, ampAncPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- **The acceptance threshold** of the amplified verifier is $\lfloor k/2 \rfloor + 1$. -/
theorem threshold_eq (n : ℕ) : V.threshold n = V.copies n / 2 + 1 := by
  have h : ((V.copies n : ℕ) : ℝ) * (2 / 3 + 1 / 3) / 2 =
      ((V.copies n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    push_cast; ring
  simp only [threshold, parallelRepetitionThreshold, h, Nat.floor_div_eq_div]

/-- **The number of copies is polynomial-time** in the input, written in binary.

Source: derived here. -/
theorem polyRaw_copies : PolyRaw (fun x : List Bool => V.copies x.length) :=
  polyRaw_parallelRepetitionCount _ _ fun n => by simp

/-- **The acceptance threshold is polynomial-time** in the input, written in binary.

Source: derived here. -/
theorem polyRaw_threshold : PolyRaw (fun x : List Bool => V.threshold x.length) :=
  (PolyRaw.natAdd (PolyRaw.natDiv V.polyRaw_copies (PolyRaw.const 2)) (PolyRaw.const 1)).congr
    fun x => (V.threshold_eq x.length).symm

/-- **The witness length of the amplified verifier is polynomial-time** in the input, written in
binary.

Source: derived here. -/
theorem polyRaw_ampWit : PolyRaw (fun x : List Bool => V.ampWit x.length) :=
  (PolyRaw.natMul V.polyRaw_copies (PolyRaw.polyEval V.wit PolyRaw.length)).congr fun _ => rfl

/-- **The ancilla count of the amplified verifier is polynomial-time** in the input, written in
binary.

Source: derived here. -/
theorem polyRaw_ampAnc : PolyRaw (fun x : List Bool => V.ampAnc x.length) :=
  (PolyRaw.natAdd (PolyRaw.natMul V.polyRaw_copies
      (PolyRaw.natAdd PolyRaw.length (PolyRaw.polyEval V.padAnc PolyRaw.length)))
    (PolyRaw.natAdd V.polyRaw_copies (PolyRaw.const 2))).congr fun _ => rfl

/-- **The ancilla count of the amplified verifier in unary.** The string of $a'(|x|)$ ones, for
the ancilla count $a'$ of the amplified verifier, is raw polynomial-time in $x$; its length is at
most a polynomial in $|x|$.

Source: derived here. -/
theorem polyRaw_ampAncUnary :
    PolyRaw (fun x : List Bool => List.replicate (V.ampAnc x.length) true) :=
  polyRaw_replicate V.polyRaw_ampAnc V.ampAncPoly
    (fun x => (V.ampAnc_le x.length).trans (eval_le_encode _ x)) true

/-- **The amplified gate generator is polynomial-time.** For a polynomial-time gate generator,
the gates of the amplified verifier are raw polynomial-time in the input.

Source: derived here. -/
theorem polyRaw_ampGates (hg : IsPolyTime V.gates) : PolyRaw V.ampGates := by
  have hlen : PolyRaw (fun x : List Bool => x.length) := PolyRaw.length
  refine (polyRaw_kfoldGates (K := fun x : List Bool => V.copies x.length)
    (T := fun x => V.threshold x.length) (N := fun x => x.length)
    (Mf := fun x => V.wit.eval x.length) (Af := fun x => V.padAnc.eval x.length) (G := V.gates)
    V.polyRaw_copies V.polyRaw_threshold hlen (PolyRaw.polyEval _ hlen)
    (PolyRaw.polyEval _ hlen) (PolyRaw.of_bits hg) (V.copiesPoly + Polynomial.X)
    (fun x => ?_) (fun x => ?_)).congr fun _ => rfl
  · have h1 := V.copies_le x.length
    have h2 := eval_le_encode V.copiesPoly x
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega
  · have h := PolyRaw.length_le_encode_list x
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega

/-- **The number of gates of the amplified verifier is polynomial-time** in the input, for a
polynomial-time gate generator. -/
theorem polyRaw_ampGates_length (hg : IsPolyTime V.gates) :
    PolyRaw (fun x => (V.ampGates x).length) :=
  pcomp (V.polyRaw_ampGates hg) PolyRaw.length

/-- **The number of qubits of the Feynman–Kitaev Hamiltonian is polynomial-time** in the input,
for a polynomial-time gate generator.

Source: derived here. -/
theorem polyRaw_fkQubits (hg : IsPolyTime V.gates) : PolyRaw V.fkQubits :=
  (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd PolyRaw.length V.polyRaw_ampWit)
    V.polyRaw_ampAnc) (V.polyRaw_ampGates_length hg)).congr fun _ => rfl

/-- **The encoded Pauli expansion of the Feynman–Kitaev Hamiltonian is polynomial-time** in the
input, for a polynomial-time gate generator; it decodes to the Pauli expansion.

Source: derived here. -/
theorem polyRaw_fkHamEnc (hg : IsPolyTime V.gates) :
    PolyRaw (fun x => FeynmanKitaev.PolyTime.fkPauliTermsEnc x (V.ampWit x.length)
      (V.ampAnc x.length) (V.ampGates x)) :=
  FeynmanKitaev.PolyTime.polyRaw_fkPauliTermsEnc PolyRaw.id V.polyRaw_ampWit V.polyRaw_ampAnc
    (V.polyRaw_ampGates hg) V.ampAncPoly
    (fun x => (V.ampAnc_le x.length).trans (eval_le_encode _ x))

/-- **The encoded expansion decodes to the Pauli expansion** of the Feynman–Kitaev
Hamiltonian. -/
theorem decodeHam_fkHamEnc (x : List Bool) :
    LocalityReduction.PolyTime.decodeHam (FeynmanKitaev.PolyTime.fkPauliTermsEnc x
      (V.ampWit x.length) (V.ampAnc x.length) (V.ampGates x)) = V.fkHam x :=
  FeynmanKitaev.PolyTime.decodeHam_fkPauliTermsEnc _ _ _ _

/-! ## Thresholds and accuracy -/

/-- **The power $2^{p(|x|)}$ of the error exponent is polynomial-time** in the input, written in
binary.

Source: derived here. -/
theorem polyRaw_two_pow_exponent :
    PolyRaw (fun x : List Bool => 2 ^ V.exponent.eval x.length) :=
  polyRaw_two_pow (PolyRaw.polyEval V.exponent PolyRaw.length) V.exponent
    (fun x => eval_le_encode _ x)

/-- **The yes-threshold of the Feynman–Kitaev Hamiltonian is polynomial-time** in the input, on
canonical encodings of rationals, for a polynomial-time gate generator.

Source: derived here. -/
theorem polyRat_lowThreshold (hg : IsPolyTime V.gates) : PolyRat V.lowThreshold :=
  (polyRat_gapLow (T := fun x => (V.ampGates x).length) (P := fun x => V.exponent.eval x.length)
    (V.polyRaw_ampGates_length hg) V.polyRaw_two_pow_exponent).congr fun _ => rfl

/-- **The no-threshold of the Feynman–Kitaev Hamiltonian is polynomial-time** in the input, on
canonical encodings of rationals, for a polynomial-time gate generator.

Source: derived here. -/
theorem polyRat_highThreshold (hg : IsPolyTime V.gates) : PolyRat V.highThreshold :=
  (polyRat_gapHigh (T := fun x => (V.ampGates x).length) (P := fun x => V.exponent.eval x.length)
    (V.polyRaw_ampGates_length hg) V.polyRaw_two_pow_exponent).congr fun _ => rfl

/-- **The accuracy of the locality reduction is polynomial-time** in the input, on canonical
encodings of rationals, for a polynomial-time gate generator.

Source: derived here. -/
theorem polyRat_accuracy (hg : IsPolyTime V.gates) : PolyRat V.accuracy :=
  (PolyRat.div (PolyRat.sub (V.polyRat_highThreshold hg) (V.polyRat_lowThreshold hg))
    (PolyRat.const 4)).congr fun _ => rfl

end VerifierData

/-! ## Polynomial-time locality reducers -/

/-- **Polynomial-time locality reducer.** A map $R$ sending a number of qubits, a rational
accuracy and a Pauli Hamiltonian to a tuple $(n', \text{terms}, \sigma, \tau)$ is polynomial-time
when, for all maps $n$, $\varepsilon$ and $H$ from bit strings that are raw polynomial-time on
canonical encodings, with $H$ an encoded Pauli expansion, the four outputs of $R$ at
$(n(x), \varepsilon(x), H(x))$ are raw polynomial-time in $x$, the rational ones on canonical
encodings. -/
def IsPolyTimeReducer (R : ℕ → ℚ → PauliHam → ℕ × List LocalTerm × ℚ × ℚ) : Prop :=
  ∀ (n : List Bool → ℕ) (ε : List Bool → ℚ)
    (H : List Bool → LocalityReduction.PolyTime.PauliHamEnc),
    PolyRaw n → PolyRat ε → PolyRaw H →
      PolyRaw (fun x => (R (n x) (ε x) (LocalityReduction.PolyTime.decodeHam (H x))).1) ∧
      PolyRaw (fun x => (R (n x) (ε x) (LocalityReduction.PolyTime.decodeHam (H x))).2.1) ∧
      PolyRat (fun x => (R (n x) (ε x) (LocalityReduction.PolyTime.decodeHam (H x))).2.2.1) ∧
      PolyRat (fun x => (R (n x) (ε x) (LocalityReduction.PolyTime.decodeHam (H x))).2.2.2)

/-- **Polynomial-time reducers are closed under pointwise equality.** -/
theorem IsPolyTimeReducer.congr {R R' : ℕ → ℚ → PauliHam → ℕ × List LocalTerm × ℚ × ℚ}
    (hR : IsPolyTimeReducer R) (h : ∀ n ε H, R n ε H = R' n ε H) : IsPolyTimeReducer R' := by
  intro n ε H hn hε hH
  obtain ⟨h1, h2, h3, h4⟩ := hR n ε H hn hε hH
  simp only [h] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **The locality reduction is a polynomial-time reducer.** The reduction of Pauli Hamiltonians
of bounded locality to 2-local Hamiltonians is a polynomial-time locality reducer.

Source: derived here. -/
theorem isPolyTimeReducer_reduce : IsPolyTimeReducer LocalityReduction.reduce :=
  fun _ _ _ hn hε hH =>
    LocalityReduction.PolyTime.polyRaw_reduce hn hε (LocalityReduction.PolyTime.PolyHam.ofEnc hH)

/-! ## The hardness map -/

section Map

variable {R : ℕ → ℚ → PauliHam → ℕ × List LocalTerm × ℚ × ℚ} {V : VerifierData}

/-- **The reduced instance is polynomial-time.** For a polynomial-time locality reducer and a
polynomial-time gate generator, the number of qubits, the terms, the scale and the shift of the
reduced instance are raw polynomial-time in the input, the scale and the shift on canonical
encodings of rationals.

Source: derived here. -/
theorem polyRaw_reducedInstance (hR : IsPolyTimeReducer R) (hg : IsPolyTime V.gates) :
    PolyRaw (fun x => (reducedInstance R V x).1) ∧
      PolyRaw (fun x => (reducedInstance R V x).2.1) ∧
      PolyRat (fun x => (reducedInstance R V x).2.2.1) ∧
      PolyRat (fun x => (reducedInstance R V x).2.2.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hR _ _ _ (V.polyRaw_fkQubits hg) (V.polyRat_accuracy hg)
    (V.polyRaw_fkHamEnc hg)
  simp only [V.decodeHam_fkHamEnc] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **The output thresholds are polynomial-time.** For a polynomial-time locality reducer and a
polynomial-time gate generator, $a'$ and $b'$ are raw polynomial-time in the input on canonical
encodings of rationals.

Source: derived here. -/
theorem polyRat_yesBound_noBound (hR : IsPolyTimeReducer R) (hg : IsPolyTime V.gates) :
    PolyRat (yesBound R V) ∧ PolyRat (noBound R V) := by
  obtain ⟨-, -, h3, h4⟩ := polyRaw_reducedInstance hR hg
  exact ⟨(PolyRat.div (PolyRat.add (PolyRat.add (V.polyRat_lowThreshold hg) h4)
      (V.polyRat_accuracy hg)) h3).congr fun _ => rfl,
    (PolyRat.div (PolyRat.sub (PolyRat.add (V.polyRat_highThreshold hg) h4)
      (V.polyRat_accuracy hg)) h3).congr fun _ => rfl⟩

/-- **The zero terms are polynomial-time.** For a polynomial-time locality reducer, a
polynomial-time gate generator and a polynomial $Q$ bounding the number of zero terms by
$Q(|x|)$, the list of zero terms appended by the hardness map is raw polynomial-time in the
input.

Source: derived here. -/
theorem polyRaw_zeroTerms (hR : IsPolyTimeReducer R) (hg : IsPolyTime V.gates)
    {Q : Polynomial ℕ}
    (hQ : ∀ x, padCount (noBound R V x - yesBound R V x) ≤ Q.eval x.length) :
    PolyRaw (fun x => List.replicate (padCount (noBound R V x - yesBound R V x)) zeroTerm) := by
  obtain ⟨hy, hn⟩ := polyRat_yesBound_noBound hR hg
  exact polyRaw_replicate (polyRaw_padCount (PolyRat.sub hn hy)) Q
    (fun x => (hQ x).trans (eval_le_encode Q x)) zeroTerm

/-- **The output instance is polynomial-time.** For a polynomial-time locality reducer, a
polynomial-time gate generator and a polynomial bound on the number of zero terms, the output
instance of the hardness map is raw polynomial-time in the input.

Source: derived here. -/
theorem polyRaw_hardInstance (hR : IsPolyTimeReducer R) (hg : IsPolyTime V.gates)
    {Q : Polynomial ℕ}
    (hQ : ∀ x, padCount (noBound R V x - yesBound R V x) ≤ Q.eval x.length) :
    PolyRaw (hardInstance R V) := by
  obtain ⟨h1, h2, -, -⟩ := polyRaw_reducedInstance hR hg
  obtain ⟨hy, hn⟩ := polyRat_yesBound_noBound hR hg
  exact (PolyRaw.pair h1 (PolyRaw.pair (PolyRaw.append h2 (polyRaw_zeroTerms hR hg hQ))
    (PolyRaw.pair hy hn))).congr fun _ => rfl

/-- **The hardness map is polynomial-time.** For a polynomial-time locality reducer, verifier
data with a polynomial-time gate generator, and a polynomial $Q$ with natural-number coefficients
such that the hardness map appends at most $Q(|x|)$ zero terms to the image of every input $x$,
the hardness map is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_hardRedWith_of (hR : IsPolyTimeReducer R) (hg : IsPolyTime V.gates)
    {Q : Polynomial ℕ}
    (hQ : ∀ x, padCount (noBound R V x - yesBound R V x) ≤ Q.eval x.length) :
    IsPolyTime (hardRedWith R V) :=
  isPolyTime_bitEncode (polyRaw_hardInstance hR hg hQ)

end Map

end Cslib.Complexity.Classes.QMA.Hardness
