/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.QubitCompression
public import CSLibExt.Computability.Complexity.QMA.TwoLocalPauli
public import CSLibExt.Computability.Complexity.QMA.EnergyTest.Acceptance

/-!
# The verifier circuit for the 2-local Hamiltonian problem

For an input $x$ of length $n$ that decodes to a 2-local Hamiltonian instance
$(n_0, (h_1, \dots, h_T), a, b)$, the verifier runs the label-controlled energy test on a list of
weighted Pauli tests read off the instance:

* the qubits touched by the terms are relabeled $0, 1, \dots$ in increasing order and placed on the
  witness register, which starts at qubit $n$ and has $2n + 2$ qubits;
* every term with distinct qubits contributes one test per two-qubit Pauli label $(\alpha, \beta)$,
  with the sign of its rational Pauli coefficient $c$ and the weight
  $\lfloor |c| \, 2^R \rfloor$ (capped at $2^R$), where $R = 2n + 7$;
* bias tests of the identity label encode the midpoint $\mu$ of $a$ and $b$, clamped to
  $[-1, T + 1]$: they carry the sign of $-\mu$ and total weight $\lfloor |\mu| \, 2^R \rfloor$,
  split into tests of weight at most $2^R$.

The index register has $K + R + 1$ qubits, where $2^K$ is the least power of two above
$17 n + 3$; the remaining ancillas hold the answer, flag and pool qubits of the energy test. An
input that does not decode gets the empty circuit. The circuit is a computable function of $x$;
this file proves that it is well formed on $n + (2n + 2) + (38 n + 23)$ qubits and has
polynomially many gates (`lhGates_wellFormed`, `lhGates_length_le`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097, Section 1;
T. Morimae, D. Nagaj and N. Schuch, Quantum proofs can be verified using only single-qubit
measurements, Physical Review A 93 (2016), 022326 (arXiv:1510.06789), Section IV.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA.EnergyTest
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Polynomial (X)

/-! ### Decoding bounds the number of terms -/

-- Parsing one block consumes at least one bit.
private theorem undelimit_length : ∀ (x : List Bool) {p r : List Bool},
    undelimit x = some (p, r) → p.length + r.length < x.length
  | false :: rest, p, r, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | true :: b :: input, p, r, h => by
    simp only [undelimit, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨p', r', hp, rfl, rfl⟩ := h
    have := undelimit_length input hp
    simp only [List.length_cons]
    omega
  | [], _, _, h => by simp [undelimit] at h
  | [true], _, _, h => by simp [undelimit] at h

-- Parsing blocks yields at most as many blocks as bits.
private theorem undelimitBlocksAux_length : ∀ (fuel : ℕ) (x : List Bool)
    {bs : List (List Bool)}, undelimitBlocksAux fuel x = some bs → bs.length ≤ x.length
  | _, [], bs, h => by
    cases ‹ℕ› <;> simp [undelimitBlocksAux] at h <;> simp [← h]
  | 0, _ :: _, _, h => by simp [undelimitBlocksAux] at h
  | fuel + 1, c :: input, bs, h => by
    simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨p, r⟩, hp, bs', hbs', rfl⟩ := h
    have h1 := undelimit_length _ hp
    have h2 := undelimitBlocksAux_length fuel r hbs'
    simp only [List.length_cons] at h1 ⊢
    omega

private theorem mapM_length {α β : Type*} (f : α → Option β) : ∀ (l : List α) {l' : List β},
    l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp at h; simp [← h]
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hm : l.mapM f with
      | none => simp [hfa, hm] at h
      | some bs =>
        obtain rfl : b :: bs = l' := by simpa [hfa, hm] using h
        simp [mapM_length f l hm]

private theorem decode_pair_eq_some {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : List Bool} {p : α × β} (h : (bitDecode x : Option (α × β)) = some p) :
    ∃ blk rest, undelimit x = some (blk, rest) ∧ bitDecode blk = some p.1 ∧
      bitDecode rest = some p.2 := by
  have h' : (match undelimit x with
    | none => none
    | some (block, rest) =>
      match (bitDecode block : Option α), (bitDecode rest : Option β) with
      | some a, some b => some (a, b)
      | _, _ => none) = some p := h
  rcases hx : undelimit x with _ | ⟨blk, rest⟩
  · rw [hx] at h'
    simp at h'
  · rw [hx] at h'
    simp only at h'
    rcases ha : (bitDecode blk : Option α) with _ | a
    · rw [ha] at h'
      simp at h'
    rcases hb : (bitDecode rest : Option β) with _ | b
    · rw [ha, hb] at h'
      simp at h'
    rw [ha, hb] at h'
    obtain rfl : (a, b) = p := Option.some.inj h'
    exact ⟨blk, rest, rfl, ha, hb⟩

/-- **A decoded list is no longer than its encoding.** If a bitstring $x$ decodes to a triple
$(u, \ell, v)$ whose middle component is a list, then $\ell$ has at most $|x|$ entries: every entry
of a list occupies a self-delimiting block of at least one bit. -/
theorem length_le_of_bitDecode {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {x : List Bool} {u : α} {l : List β} {v : γ}
    (h : (bitDecode x : Option (α × List β × γ)) = some (u, l, v)) : l.length ≤ x.length := by
  obtain ⟨blk, rest, hx, -, hrest⟩ := decode_pair_eq_some h
  obtain ⟨blk2, rest2, hrest2, hl, -⟩ := decode_pair_eq_some hrest
  have hl' : ((undelimitBlocks blk2).bind (·.mapM bitDecode) : Option (List β)) = some l := hl
  rcases hb : undelimitBlocks blk2 with _ | bs
  · rw [hb] at hl'
    simp at hl'
  · rw [hb] at hl'
    simp only [Option.bind_some] at hl'
    have h1 := mapM_length _ bs hl'
    have h2 := undelimitBlocksAux_length _ _ hb
    have h3 := undelimit_length _ hx
    have h4 := undelimit_length _ hrest2
    omega

/-! ### Parameters -/

/-- **Bound on the number of tests.** $17 n + 3$, more than the number of Pauli tests built from
an input of length $n$. -/
def labelBound (n : ℕ) : ℕ := 17 * n + 3

/-- **Label bits.** $K = \lfloor \log_2 (17 n + 3) \rfloor + 1$, so that $2^K$ exceeds the number
of tests and is at most twice the bound. -/
def indexBits (n : ℕ) : ℕ := Nat.log 2 (labelBound n) + 1

/-- **Weight bits.** $R = 2n + 7$, the precision of the test weights. -/
def weightBits (n : ℕ) : ℕ := 2 * n + 7

/-- **Number of witness qubits.** $2 n + 2$. -/
def witnessCount (n : ℕ) : ℕ := 2 * n + 2

/-- **Number of ancilla qubits.** $38 n + 23$. -/
def ancillaCount (n : ℕ) : ℕ := 38 * n + 23

/-- **Extra work ancillas.** The ancillas outside the index register of $K + R + 1$ qubits. -/
def extraCount (n : ℕ) : ℕ := ancillaCount n - (indexBits n + (weightBits n + 1))

/-- **Answer qubit** of the energy test, the first ancilla. -/
def ancQubit (n : ℕ) : ℕ := n + witnessCount n

/-- **Flag qubit** of the energy test, the second ancilla. -/
def flagQubit (n : ℕ) : ℕ := n + witnessCount n + 1

/-- **Pool qubits** of the energy test: $K + R$ ancillas after the flag qubit. -/
def poolQubits (n : ℕ) : List ℕ :=
  (List.range (indexBits n + weightBits n)).map fun i => n + witnessCount n + 2 + i

/-- **Witness polynomial.** $2X + 2$. -/
noncomputable def witnessPoly : Polynomial ℕ := 2 * X + 2

/-- **Ancilla polynomial.** $38X + 23$. -/
noncomputable def ancillaPoly : Polynomial ℕ := 38 * X + 23

/-- **Gate-count polynomial.** A bound on the number of gates of the verifier. -/
noncomputable def sizePoly : Polynomial ℕ :=
  (17 * X + 3) + (2 * X + 7) + 15 +
    (17 * X + 2) * (2 * ((2 * X + 8) * (12 * (19 * X + 10) + 1)) + 40)

/-- **Gap polynomial.** $8 (17X + 3)(X + 1)$. -/
noncomputable def gapPoly : Polynomial ℕ := 8 * ((17 * X + 3) * (X + 1))

theorem witnessPoly_eval (n : ℕ) : witnessPoly.eval n = witnessCount n := by
  simp only [witnessPoly, witnessCount, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]

theorem ancillaPoly_eval (n : ℕ) : ancillaPoly.eval n = ancillaCount n := by
  simp only [ancillaPoly, ancillaCount, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]

theorem sizePoly_eval (n : ℕ) : sizePoly.eval n =
    (17 * n + 3) + (2 * n + 7) + 15 +
      (17 * n + 2) * (2 * ((2 * n + 8) * (12 * (19 * n + 10) + 1)) + 40) := by
  simp only [sizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]

theorem gapPoly_eval (n : ℕ) : gapPoly.eval n = 8 * (labelBound n * (n + 1)) := by
  simp only [gapPoly, labelBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]

theorem labelBound_lt_two_pow (n : ℕ) : labelBound n < 2 ^ indexBits n :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_pow_indexBits_le (n : ℕ) : 2 ^ indexBits n ≤ 2 * labelBound n := by
  unfold indexBits
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (show labelBound n ≠ 0 by unfold labelBound; omega)
  omega

theorem indexBits_le (n : ℕ) : indexBits n ≤ labelBound n := by
  unfold indexBits
  have := Nat.log_lt_self 2 (show labelBound n ≠ 0 by unfold labelBound; omega)
  omega

/-- **The precision is large enough.** $4 (n + 1)(16 n + 1) \le 2^R$. -/
theorem precision_le (n : ℕ) : 4 * (n + 1) * (16 * n + 1) ≤ 2 ^ weightBits n := by
  have h := Nat.lt_two_pow_self (n := n)
  have : 2 ^ weightBits n = 2 ^ n * 2 ^ n * 128 := by
    unfold weightBits
    ring
  rw [this]
  nlinarith

theorem index_add_weight_lt_ancilla (n : ℕ) :
    indexBits n + weightBits n + 2 + (indexBits n + (weightBits n + 1)) ≤ ancillaCount n := by
  have := indexBits_le n
  unfold labelBound at this
  unfold weightBits ancillaCount
  omega

theorem extraCount_ge (n : ℕ) : indexBits n + weightBits n + 2 ≤ extraCount n := by
  have := index_add_weight_lt_ancilla n
  unfold extraCount
  omega

/-! ### The tests -/

/-- **Bit pairs**, in the order $00, 01, 10, 11$. -/
def bitPairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- **The sixteen two-qubit Pauli labels**, as pairs of $X$ and $Z$ letter bits. -/
def pauliLabels : List ((Bool × Bool) × (Bool × Bool)) :=
  bitPairs.flatMap fun xa => bitPairs.map fun zb => (xa, zb)

/-- **Letter bits of a bit pair** as a map $\{0, 1\} \to \mathbb{Z}/2$. -/
def labelBits (v : Bool × Bool) : Fin 2 → ZMod 2 := ![zbit v.1, zbit v.2]

/-- **Weight of a coefficient.** For a rational $c = p/q$ in lowest terms and a precision $R$, the
natural number $\lfloor |p| 2^R / q \rfloor = \lfloor |c| \, 2^R \rfloor$. -/
def coeffWeight (R : ℕ) (c : ℚ) : ℕ := c.num.natAbs * 2 ^ R / c.den

/-- **Test of a coefficient.** The Pauli test of a label at two qubits with the sign of $c$ and the
weight of $c$, capped at $2^R$. -/
def coeffTest (R q₁ q₂ : ℕ) (lab : (Bool × Bool) × (Bool × Bool)) (c : ℚ) : PauliTest :=
  ((q₁, q₂), lab, decide (c < 0), min (coeffWeight R c) (2 ^ R))

/-- **Tests of a term.** For a term $(i, j, e)$ with $i \ne j$, one test per Pauli label at the
qubits $n + \operatorname{rank}(i)$ and $n + \operatorname{rank}(j)$ for the coefficient of the
label; no tests if $i = j$. Ranks are taken in a list $L$ of qubits. -/
def termTests (n R : ℕ) (L : List ℕ) (t : LocalTerm) : List PauliTest :=
  if t.1 = t.2.1 then [] else
    pauliLabels.map fun lab =>
      coeffTest R (n + qubitRank L t.1) (n + qubitRank L t.2.1) lab
        (termPauliCoeff t.2.2 (labelBits lab.1) (labelBits lab.2))

/-- **Clamped midpoint.** $\max(-1, \min((a + b)/2, T + 1))$. -/
def biasMid (T : ℕ) (a b : RatEnc) : ℚ := max (-1) (min ((toRat a + toRat b) / 2) (T + 1))

/-- **Identity test** at the qubits $n$ and $n + 1$ with a sign flag and a weight. -/
def biasTest (n : ℕ) (neg : Bool) (w : ℕ) : PauliTest :=
  ((n, n + 1), ((false, false), (false, false)), neg, w)

/-- **Bias tests.** Identity tests with the sign of $-\mu$ and total weight the weight of $-\mu$:
as many tests of weight $2^R$ as fit, and one test with the remainder. -/
def biasTests (n R : ℕ) (μ : ℚ) : List PauliTest :=
  List.replicate (coeffWeight R (-μ) / 2 ^ R) (biasTest n (decide (-μ < 0)) (2 ^ R)) ++
    [biasTest n (decide (-μ < 0)) (coeffWeight R (-μ) % 2 ^ R)]

/-- **All tests of an instance.** The tests of every term, ranked among the touched qubits,
followed by the bias tests of the clamped midpoint. -/
def lhTests (n : ℕ) (terms : List LocalTerm) (a b : RatEnc) : List PauliTest :=
  terms.flatMap (termTests n (weightBits n) (touchedQubits terms)) ++
    biasTests n (weightBits n) (biasMid terms.length a b)

/-- **Verifier circuit of an instance** for inputs of length $n$. -/
def lhCircuit (n : ℕ) (terms : List LocalTerm) (a b : RatEnc) : List QGate :=
  energyTestCircuit (n + witnessCount n + extraCount n) (indexBits n) (weightBits n)
    (ancQubit n) (flagQubit n) (poolQubits n) (lhTests n terms a b)

/-- **Verifier gate generator for the 2-local Hamiltonian problem.** Decode the input; on
success run the energy-test circuit of the decoded instance, and otherwise output no gates. -/
def lhGates (x : List Bool) : List QGate :=
  match (bitDecode x : Option (ℕ × List LocalTerm × RatEnc × RatEnc)) with
  | some (_, terms, a, b) => lhCircuit x.length terms a b
  | none => []

theorem lhGates_of_bitDecode {x : List Bool} {n₀ : ℕ} {terms : List LocalTerm} {a b : RatEnc}
    (h : (bitDecode x : Option (ℕ × List LocalTerm × RatEnc × RatEnc)) = some (n₀, terms, a, b)) :
    lhGates x = lhCircuit x.length terms a b := by
  simp [lhGates, h]

/-! ### Weights -/

/-- **Rounding error of a weight.** $|\sigma \lfloor |c| 2^R \rfloor - 2^R c| \le 1$, where
$\sigma = -1$ if $c < 0$ and $\sigma = 1$ otherwise. -/
theorem coeffWeight_err (R : ℕ) (c : ℚ) :
    |(if c < 0 then (-1 : ℝ) else 1) * (coeffWeight R c : ℝ) - 2 ^ R * (c : ℝ)| ≤ 1 := by
  have hden : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have hdm := Nat.div_add_mod (c.num.natAbs * 2 ^ R) c.den
  have hml := Nat.mod_lt (c.num.natAbs * 2 ^ R) c.den_pos
  have hw1 : (c.den : ℝ) * coeffWeight R c ≤ c.num.natAbs * 2 ^ R := by
    unfold coeffWeight
    exact_mod_cast (by omega :
      c.den * (c.num.natAbs * 2 ^ R / c.den) ≤ c.num.natAbs * 2 ^ R)
  have hw2 : (c.num.natAbs * 2 ^ R : ℝ) < c.den * coeffWeight R c + c.den := by
    unfold coeffWeight
    exact_mod_cast (by omega :
      c.num.natAbs * 2 ^ R < c.den * (c.num.natAbs * 2 ^ R / c.den) + c.den)
  have habs : |(c : ℝ)| * c.den = (c.num.natAbs : ℝ) := by
    have h1 : (c : ℝ) = c.num / c.den := by exact_mod_cast (Rat.num_div_den c).symm
    rw [h1, abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne', ← Int.cast_abs]
    simp
  have key : abs ((coeffWeight R c : ℝ) - 2 ^ R * abs (c : ℝ)) ≤ 1 := by
    have hp : (0 : ℝ) < 2 ^ R := by positivity
    rw [abs_le]
    constructor
    · have : (c.den : ℝ) * (2 ^ R * |(c : ℝ)|) < c.den * (coeffWeight R c + 1) := by nlinarith
      have := lt_of_mul_lt_mul_left this hden.le
      linarith
    · have : (c.den : ℝ) * coeffWeight R c ≤ c.den * (2 ^ R * |(c : ℝ)|) := by nlinarith
      have := le_of_mul_le_mul_left this hden
      linarith
  split_ifs with hc
  · have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
    rw [abs_of_neg hc'] at key
    rw [abs_le] at key ⊢
    constructor <;> linarith [key.1, key.2]
  · have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast not_lt.mp hc
    rw [abs_of_nonneg hc'] at key
    simpa using key

/-- **Weights do not exceed the scaled absolute value.** $\lfloor |c| 2^R \rfloor \le |c| 2^R$. -/
theorem coeffWeight_le (R : ℕ) (c : ℚ) : (coeffWeight R c : ℝ) ≤ 2 ^ R * |(c : ℝ)| := by
  have hden : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have hw1 : (c.den : ℝ) * coeffWeight R c ≤ c.num.natAbs * 2 ^ R := by
    unfold coeffWeight
    have := Nat.div_add_mod (c.num.natAbs * 2 ^ R) c.den
    exact_mod_cast (by omega :
      c.den * (c.num.natAbs * 2 ^ R / c.den) ≤ c.num.natAbs * 2 ^ R)
  have habs : |(c : ℝ)| * c.den = (c.num.natAbs : ℝ) := by
    have h1 : (c : ℝ) = c.num / c.den := by exact_mod_cast (Rat.num_div_den c).symm
    rw [h1, abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne', ← Int.cast_abs]
    simp
  have : (c.den : ℝ) * coeffWeight R c ≤ c.den * (2 ^ R * |(c : ℝ)|) :=
    calc (c.den : ℝ) * coeffWeight R c ≤ c.num.natAbs * 2 ^ R := hw1
      _ = c.den * (2 ^ R * |(c : ℝ)|) := by rw [← habs]; ring
  exact le_of_mul_le_mul_left this hden

/-- **Weights of coefficients at most $1$ in absolute value are at most $2^R$.** -/
theorem coeffWeight_le_two_pow {R : ℕ} {c : ℚ} (hc : |c| ≤ 1) : coeffWeight R c ≤ 2 ^ R := by
  have h := coeffWeight_le R c
  have hc' : |(c : ℝ)| ≤ 1 := by exact_mod_cast hc
  have : (coeffWeight R c : ℝ) ≤ 2 ^ R := by
    calc (coeffWeight R c : ℝ) ≤ 2 ^ R * |(c : ℝ)| := h
      _ ≤ 2 ^ R * 1 := by gcongr
      _ = 2 ^ R := mul_one _
  exact_mod_cast this

/-! ### Sizes -/

theorem length_termTests_le (n R : ℕ) (L : List ℕ) (t : LocalTerm) :
    (termTests n R L t).length ≤ 16 := by
  unfold termTests
  split_ifs
  · simp
  · simp [pauliLabels, bitPairs]

theorem length_flatMap_termTests_le (n R : ℕ) (L : List ℕ) (terms : List LocalTerm) :
    (terms.flatMap (termTests n R L)).length ≤ 16 * terms.length := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_termTests_le n R L t
    omega

theorem abs_biasMid_le (T : ℕ) (a b : RatEnc) : |biasMid T a b| ≤ T + 1 := by
  unfold biasMid
  rw [abs_le]
  constructor
  · have : (-1 : ℚ) ≤ max (-1) (min ((toRat a + toRat b) / 2) (T + 1)) := le_max_left _ _
    have : (0 : ℚ) ≤ T := by positivity
    linarith
  · have : (0 : ℚ) ≤ T := by positivity
    exact max_le (by linarith) (min_le_right _ _)

theorem length_biasTests_le (n R : ℕ) {μ : ℚ} {T : ℕ} (hμ : |μ| ≤ T + 1) :
    (biasTests n R μ).length ≤ T + 2 := by
  unfold biasTests
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  have h := coeffWeight_le R (-μ)
  have hμ' : |((-μ : ℚ) : ℝ)| ≤ T + 1 := by push_cast; rw [abs_neg]; exact_mod_cast hμ
  have hw : (coeffWeight R (-μ) : ℝ) ≤ (T + 1) * 2 ^ R := by
    calc (coeffWeight R (-μ) : ℝ) ≤ 2 ^ R * |((-μ : ℚ) : ℝ)| := h
      _ ≤ 2 ^ R * (T + 1) := by gcongr
      _ = (T + 1) * 2 ^ R := mul_comm _ _
  have hw' : coeffWeight R (-μ) ≤ (T + 1) * 2 ^ R := by exact_mod_cast hw
  have : coeffWeight R (-μ) / 2 ^ R ≤ T + 1 :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hw')
  omega

theorem length_lhTests_le (n : ℕ) (terms : List LocalTerm) (a b : RatEnc) :
    (lhTests n terms a b).length ≤ 17 * terms.length + 2 := by
  unfold lhTests
  rw [List.length_append]
  have h1 := length_flatMap_termTests_le n (weightBits n) (touchedQubits terms) terms
  have h2 := length_biasTests_le n (weightBits n) (abs_biasMid_le terms.length a b)
  omega

/-! ### Layout and well-formedness -/

theorem layoutOK (n : ℕ) :
    LayoutOK (n + witnessCount n + extraCount n) (indexBits n) (weightBits n) (ancQubit n)
      (flagQubit n) (poolQubits n) := by
  have hx := extraCount_ge n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ancQubit witnessCount
    omega
  · unfold flagQubit
    omega
  · unfold ancQubit
    omega
  · unfold flagQubit
    omega
  · intro q hq
    simp only [poolQubits, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    omega
  · simp only [ancQubit, flagQubit, poolQubits, List.nodup_cons, List.mem_cons, List.mem_map,
      List.mem_range, not_or, not_exists, not_and]
    refine ⟨⟨by omega, fun i _ => by omega⟩, fun i _ => by omega, ?_⟩
    exact (List.nodup_range (n := _)).map fun _ _ h => Nat.add_left_cancel h
  · simp [poolQubits]

/-- **Ranks of touched qubits are below twice the number of terms.** -/
theorem qubitRank_lt_two_mul {terms : List LocalTerm} {q : ℕ}
    (hq : q ∈ touchedQubits terms) : qubitRank (touchedQubits terms) q < 2 * terms.length :=
  lt_of_lt_of_le (qubitRank_lt_length hq) (compressInstance_fst_le_two_mul terms)

theorem testOK_termTests {n : ℕ} {terms : List LocalTerm} (hT : terms.length ≤ n)
    {t : LocalTerm} (ht : t ∈ terms) :
    ∀ T ∈ termTests n (weightBits n) (touchedQubits terms) t,
      TestOK (n + witnessCount n + extraCount n) (weightBits n) (ancQubit n) (flagQubit n)
        (poolQubits n) T := by
  intro T hT'
  unfold termTests at hT'
  split_ifs at hT' with hij
  · simp at hT'
  simp only [List.mem_map] at hT'
  obtain ⟨lab, -, rfl⟩ := hT'
  have hi : t.1 ∈ touchedQubits terms := mem_touchedQubits.mpr ⟨t, ht, Or.inl rfl⟩
  have hj : t.2.1 ∈ touchedQubits terms := mem_touchedQubits.mpr ⟨t, ht, Or.inr rfl⟩
  have hri := qubitRank_lt_two_mul hi
  have hrj := qubitRank_lt_two_mul hj
  have hne : qubitRank (touchedQubits terms) t.1 ≠ qubitRank (touchedQubits terms) t.2.1 :=
    fun h => hij (qubitRank_injOn hi hj h)
  have hx := extraCount_ge n
  unfold TestOK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [coeffTest]
    omega
  · simp only [coeffTest, witnessCount]
    omega
  · simp only [coeffTest, witnessCount]
    omega
  · simp only [coeffTest, ancQubit, flagQubit, poolQubits, witnessCount, List.mem_cons,
      List.mem_map, List.mem_range, not_or, not_exists, not_and]
    refine ⟨by omega, by omega, fun i _ => by omega⟩
  · simp only [coeffTest, ancQubit, flagQubit, poolQubits, witnessCount, List.mem_cons,
      List.mem_map, List.mem_range, not_or, not_exists, not_and]
    refine ⟨by omega, by omega, fun i _ => by omega⟩
  · exact min_le_right _ _

theorem testOK_biasTests (n : ℕ) (μ : ℚ) :
    ∀ T ∈ biasTests n (weightBits n) μ,
      TestOK (n + witnessCount n + extraCount n) (weightBits n) (ancQubit n) (flagQubit n)
        (poolQubits n) T := by
  have hx := extraCount_ge n
  have hbase : ∀ (neg : Bool) (w : ℕ), w ≤ 2 ^ weightBits n →
      TestOK (n + witnessCount n + extraCount n) (weightBits n) (ancQubit n) (flagQubit n)
        (poolQubits n) (biasTest n neg w) := by
    intro neg w hw
    unfold TestOK
    refine ⟨?_, ?_, ?_, ?_, ?_, hw⟩
    · simp [biasTest]
    · simp only [biasTest, witnessCount]
      omega
    · simp only [biasTest, witnessCount]
      omega
    · simp only [biasTest, ancQubit, flagQubit, poolQubits, witnessCount, List.mem_cons,
        List.mem_map, List.mem_range, not_or, not_exists, not_and]
      refine ⟨by omega, by omega, fun i _ => by omega⟩
    · simp only [biasTest, ancQubit, flagQubit, poolQubits, witnessCount, List.mem_cons,
        List.mem_map, List.mem_range, not_or, not_exists, not_and]
      refine ⟨by omega, by omega, fun i _ => by omega⟩
  intro T hT
  simp only [biasTests, List.mem_append, List.mem_replicate, List.mem_singleton] at hT
  rcases hT with ⟨-, rfl⟩ | rfl
  · exact hbase _ _ le_rfl
  · exact hbase _ _ (Nat.mod_lt _ (by positivity)).le

theorem testOK_lhTests {n : ℕ} {terms : List LocalTerm} (hT : terms.length ≤ n) (a b : RatEnc) :
    ∀ T ∈ lhTests n terms a b,
      TestOK (n + witnessCount n + extraCount n) (weightBits n) (ancQubit n) (flagQubit n)
        (poolQubits n) T := by
  intro T hT'
  simp only [lhTests, List.mem_append, List.mem_flatMap] at hT'
  rcases hT' with ⟨t, ht, hT''⟩ | hT''
  · exact testOK_termTests hT ht T hT''
  · exact testOK_biasTests n _ T hT''

/-- **Splitting the register.** The register of the verifier splits into the work register and
the index register. -/
theorem register_eq (n : ℕ) :
    n + witnessCount n + ancillaCount n =
      n + witnessCount n + extraCount n + (indexBits n + (weightBits n + 1)) := by
  have := index_add_weight_lt_ancilla n
  unfold extraCount
  omega

/-- **The verifier is well formed.** Every gate of the verifier circuit on an input $x$ of length
$n$ is a well-formed gate on $n + (2n + 2) + (38 n + 23)$ qubits. -/
theorem lhGates_wellFormed (x : List Bool) :
    ∀ g ∈ lhGates x,
      QGateWellFormed (x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length) g := by
  intro g hg
  rw [witnessPoly_eval, ancillaPoly_eval, register_eq]
  unfold lhGates at hg
  split at hg
  · rename_i terms a b hdec
    exact energyTestCircuit_wellFormed (layoutOK x.length) _
      (testOK_lhTests (length_le_of_bitDecode hdec) a b) g hg
  · simp at hg

/-- **The register is nonempty.** -/
theorem register_pos (x : List Bool) :
    0 < x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length := by
  rw [witnessPoly_eval]
  unfold witnessCount
  omega

/-- **The verifier has polynomially many gates.** -/
theorem lhGates_length_le (x : List Bool) : (lhGates x).length ≤ sizePoly.eval x.length := by
  rw [sizePoly_eval]
  unfold lhGates
  split
  · rename_i terms a b hdec
    have hT := length_le_of_bitDecode hdec
    have hL := length_lhTests_le x.length terms a b
    have hK := indexBits_le x.length
    unfold labelBound at hK
    refine (energyTestCircuit_length_le _ _ _ _ _ _ _).trans ?_
    unfold weightBits
    have hL' : (lhTests x.length terms a b).length ≤ 17 * x.length + 2 := by omega
    have h2 : 12 * (indexBits x.length + (2 * x.length + 7)) + 1 ≤
        12 * (19 * x.length + 10) + 1 := by omega
    have h3 : (2 * x.length + 7 + 1) * (12 * (indexBits x.length + (2 * x.length + 7)) + 1) ≤
        (2 * x.length + 8) * (12 * (19 * x.length + 10) + 1) := Nat.mul_le_mul (by omega) h2
    have h4 : (lhTests x.length terms a b).length *
          (2 * ((2 * x.length + 7 + 1) * (12 * (indexBits x.length + (2 * x.length + 7)) + 1)) +
            40) ≤
        (17 * x.length + 2) * (2 * ((2 * x.length + 8) * (12 * (19 * x.length + 10) + 1)) + 40) :=
      Nat.mul_le_mul hL' (by omega)
    omega
  · simp

end Cslib.Complexity.Classes.QMA.LocalHamiltonian
