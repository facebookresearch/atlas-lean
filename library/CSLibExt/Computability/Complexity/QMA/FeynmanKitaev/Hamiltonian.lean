/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Clock

/-!
# The Feynman–Kitaev Hamiltonian

For a verifier circuit $g_1, \dots, g_T$ on $N = |x| + m + a$ system qubits (input, witness,
ancillas), the Feynman–Kitaev Hamiltonian acts on the system qubits followed by $T$ clock qubits
$N, \dots, N + T - 1$, clock qubit $N + k$ reading $1$ at time $t$ exactly when $k < t$. It is the
sum of four parts, each a finite sum of positive semidefinite local terms:

* $H_{\mathrm{clock}}$: for $r \le T - 2$, the projector onto the forbidden pattern $0, 1$ on
  clock qubits $N + r$, $N + r + 1$ (`clockTerm`);
* $H_{\mathrm{in}}$: for each input qubit $q < |x|$, the projector onto a value of qubit $q$
  different from $x_q$ while clock qubit $N$ reads $0$, and the same check against $0$ for each
  ancilla qubit (`inputTerm`);
* $H_{\mathrm{out}}$: the projector onto qubit $0$ reading $0$ while clock qubit $N + T - 1$ reads
  $1$ (`outputTerm`);
* $H_{\mathrm{prop}}$: for $t = 1, \dots, T$, the term
  $\frac12 (I \otimes (|t\rangle\langle t| + |t-1\rangle\langle t-1|) - U_t \otimes
  |t\rangle\langle t-1| - U_t^\dagger \otimes |t-1\rangle\langle t|)$ on the two qubits of
  $g_t$ and the clock window of time $t$ (`propTerm`), at most $5$ qubits.

Every term is `embedLocal` of an explicit local matrix at explicit addresses (`prodAddr`), with
the system addresses first; `clockTerm_support`, `inputTerm_support`, `outputTerm_support` and
`propTerm_support` record that the addresses are distinct qubits of the register. Every part is
positive semidefinite, and so is the weighted sum with nonnegative weights. The clock Hamiltonian
is diagonal and its kernel is the legal subspace of states with unary clocks
(`clockHamiltonian_mulVec_eq_zero_iff`); the propagation Hamiltonian preserves that subspace
(`propHamiltonian_mulVec_legal`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the
local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097 (arXiv:quant-ph/0406180),
Section 2; D. Aharonov and T. Naveh, Quantum NP - a survey, arXiv:quant-ph/0210077, Section 4.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates Cslib.Complexity.Classes.QMA

/-! ## Gates as local operators -/

/-- **Bit vectors of length two as bit pairs.** -/
def bitPairEquiv : (Fin 2 → ZMod 2) ≃ Fin 2 × Fin 2 where
  toFun y := ((y 0 : Fin 2), (y 1 : Fin 2))
  invFun p := ![(p.1 : ZMod 2), (p.2 : ZMod 2)]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- **Matrix of a gate on bit vectors.** The $4 \times 4$ matrix encoded by a gate, with rows and
columns indexed by bit vectors $(y_0, y_1)$, where $y_0$ is the bit of the first gate qubit and
$y_1$ the bit of the second. -/
noncomputable def gateLocal (g : QGate) : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  (matrixOfEntries g.2.2).submatrix bitPairEquiv bitPairEquiv

/-- **Gate addresses.** The two qubits a gate acts on, as an address map. -/
def gateAddr (g : QGate) : Fin 2 → ℕ := ![g.1, g.2.1]

theorem gateAddr_injective {g : QGate} (h : g.1 < g.2.1) : Function.Injective (gateAddr g) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [gateAddr]

theorem gateAddr_lt {N : ℕ} {g : QGate} (hg : QGateWellFormed N g) (i : Fin 2) :
    gateAddr g i < N := by
  obtain ⟨h1, h2, -⟩ := hg
  fin_cases i <;> simp [gateAddr] <;> omega

/-- **A well-formed gate is unitary on bit vectors.** -/
theorem gateLocal_conjTranspose_mul_self {N : ℕ} {g : QGate} (hg : QGateWellFormed N g) :
    (gateLocal g)ᴴ * gateLocal g = 1 := by
  rw [gateLocal, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hg.2.2, Matrix.submatrix_one_equiv]

/-- **The embedded gate is the gate matrix.** Embedding the matrix of a gate at its two qubits
gives its $2^N \times 2^N$ gate matrix. -/
theorem embedLocal_gateLocal (N : ℕ) (g : QGate) :
    embedLocal N (gateAddr g) (gateLocal g) = gateMatrix N g := by
  ext s t
  have hcast : ∀ b : Fin 2, (((b : Fin 2).val : ℕ) : ZMod 2) = b := fun b => by
    fin_cases b <;> rfl
  have hiff : (∀ q : ℕ, (∀ i, gateAddr g i ≠ q) → qBit q s.val = qBit q t.val) ↔
      (∀ k : Fin N, k.val ≠ g.1 → k.val ≠ g.2.1 → qBit k.val s.val = qBit k.val t.val) := by
    constructor
    · intro h k h1 h2
      exact h k fun i => by fin_cases i <;> simp [gateAddr] <;> omega
    · intro h q hq
      have h1 : g.1 ≠ q := hq 0
      have h2 : g.2.1 ≠ q := hq 1
      by_cases hqN : q < N
      · exact h ⟨q, hqN⟩ (Ne.symm h1) (Ne.symm h2)
      · have hle : 2 ^ N ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hqN)
        have hs : qBit q s.val = 0 := by
          apply Fin.ext
          simp [qBit, Nat.div_eq_of_lt (lt_of_lt_of_le s.isLt hle)]
        have ht : qBit q t.val = 0 := by
          apply Fin.ext
          simp [qBit, Nat.div_eq_of_lt (lt_of_lt_of_le t.isLt hle)]
        rw [hs, ht]
  simp only [embedLocal, gateMatrix]
  by_cases h : ∀ k : Fin N, k.val ≠ g.1 → k.val ≠ g.2.1 → qBit k.val s.val = qBit k.val t.val
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    have hl : ∀ u : Fin (2 ^ N), bitPairEquiv (localBits (gateAddr g) u.val) =
        (qBit g.1 u.val, qBit g.2.1 u.val) := fun u => Prod.ext (hcast _) (hcast _)
    change matrixOfEntries g.2.2 (bitPairEquiv _) (bitPairEquiv _) = _
    rw [hl, hl]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mp h')]

/-! ## The terms of the Feynman–Kitaev Hamiltonian -/

section Terms

variable (N T : ℕ)

/-- **Clock penalty term.** On $N$ system qubits followed by $T$ clock qubits, the projector onto
the pattern $0, 1$ at the clock qubits $N + r$ and $N + r + 1$ (no system qubit): it penalizes a
clock that reads $0$ at position $r$ and $1$ at position $r + 1$. -/
noncomputable def clockTerm (r : ℕ) : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ :=
  embedLocal (N + T) (prodAddr N (![] : Fin 0 → ℕ) ![r, r + 1])
    (localKron 1 (localOuter ![0, 1] ![0, 1]))

/-- **Input term.** On $N$ system qubits followed by $T$ clock qubits, the projector onto the
states whose system qubit $q$ differs from the bit $b$ and whose first clock qubit $N$ reads $0$:
it penalizes a wrong value of qubit $q$ at time $0$. -/
noncomputable def inputTerm (q : ℕ) (b : Bool) :
    Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ :=
  embedLocal (N + T) (prodAddr N ![q] ![0])
    (localKron (localOuter ![if b then 0 else 1] ![if b then 0 else 1]) (localOuter ![0] ![0]))

/-- **Output term.** On $N$ system qubits followed by $T$ clock qubits, the projector onto the
states whose output qubit $0$ reads $0$ and whose last clock qubit $N + T - 1$ reads $1$: it
penalizes rejection at the final time. -/
noncomputable def outputTerm : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ :=
  embedLocal (N + T) (prodAddr N ![0] ![T - 1])
    (localKron (localOuter ![0] ![0]) (localOuter ![1] ![1]))

/-- **Local propagation operator.** For the transition at time $t$ through the gate $g$ with matrix
$U$, on the two gate qubits followed by the clock window of time $t$, the operator
$\frac12 \bigl(I \otimes (|t\rangle\langle t| + |t-1\rangle\langle t-1|) - U \otimes
|t\rangle\langle t-1| - U^\dagger \otimes |t-1\rangle\langle t|\bigr)$, where $|s\rangle$ stands
for the window bits of the unary clock state at time $s$. -/
noncomputable def propLocal (t : ℕ) (g : QGate) :
    Matrix (Fin (2 + (clockWindow T t).length) → ZMod 2)
      (Fin (2 + (clockWindow T t).length) → ZMod 2) ℂ :=
  (1 / 2 : ℂ) •
    (localKron 1 (localOuter (clockPattern T t t) (clockPattern T t t) +
        localOuter (clockPattern T t (t - 1)) (clockPattern T t (t - 1))) -
      localKron (gateLocal g) (localOuter (clockPattern T t t) (clockPattern T t (t - 1))) -
      localKron (gateLocal g)ᴴ (localOuter (clockPattern T t (t - 1)) (clockPattern T t t)))

/-- **Propagation term.** On $N$ system qubits followed by $T$ clock qubits, the local propagation
operator of the transition at time $t$ through the gate $g$, acting on the two gate qubits and on
the clock window of time $t$ (at most $5$ qubits). -/
noncomputable def propTerm (t : ℕ) (g : QGate) :
    Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ :=
  embedLocal (N + T) (prodAddr N (gateAddr g) (windowAddr T t)) (propLocal T t g)

end Terms

/-! ## The Hamiltonian -/

/-- **Clock Hamiltonian.** The sum of the clock penalty terms at the clock positions
$r = 0, \dots, T - 2$. Its kernel consists of the states whose clock is a unary state. -/
noncomputable def clockHamiltonian (N T : ℕ) : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ :=
  ∑ r ∈ Finset.range (T - 1), clockTerm N T r

/-- **Input Hamiltonian.** For an input $x$, a witness register of $m$ qubits and $a$ ancilla
qubits, on $N = |x| + m + a$ system qubits followed by $T$ clock qubits: the sum of the input
terms checking qubit $q$ against $x_q$ for $q < |x|$, and of the input terms checking the ancilla
qubits $|x| + m + j$, $j < a$, against $0$. -/
noncomputable def inputHamiltonian (x : List Bool) (m a T : ℕ) :
    Matrix (Fin (2 ^ (x.length + m + a + T))) (Fin (2 ^ (x.length + m + a + T))) ℂ :=
  ∑ q : Fin x.length, inputTerm (x.length + m + a) T q x[q] +
    ∑ j ∈ Finset.range a, inputTerm (x.length + m + a) T (x.length + m + j) false

/-- **Output Hamiltonian.** The output term: on $N$ system qubits followed by $T$ clock qubits,
the projector onto rejection (qubit $0$ reads $0$) at the final time. -/
noncomputable def outputHamiltonian (N T : ℕ) : Matrix (Fin (2 ^ (N + T))) (Fin (2 ^ (N + T))) ℂ :=
  outputTerm N T

/-- **Propagation Hamiltonian.** For a gate list $g_1, \dots, g_T$ on $N$ system qubits, the sum
of the propagation terms of the transitions at times $t = 1, \dots, T$, the transition at time $t$
going through the gate $g_t$. -/
noncomputable def propHamiltonian (N : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ (N + gs.length))) (Fin (2 ^ (N + gs.length))) ℂ :=
  ∑ i : Fin gs.length, propTerm N gs.length (i.val + 1) gs[i]

/-- **Weighted Feynman–Kitaev Hamiltonian.** For an input $x$, a witness register of $m$ qubits,
$a$ ancilla qubits, a gate list of length $T$ and real weights $J_{\mathrm{in}}$,
$J_{\mathrm{out}}$, $J_{\mathrm{clock}}$ and $J_{\mathrm{prop}}$, the matrix
$J_{\mathrm{in}} H_{\mathrm{in}} + J_{\mathrm{out}} H_{\mathrm{out}} +
J_{\mathrm{clock}} H_{\mathrm{clock}} + J_{\mathrm{prop}} H_{\mathrm{prop}}$ on $|x| + m + a$
system qubits followed by $T$ clock qubits. -/
noncomputable def fkHamiltonianWeighted (x : List Bool) (m a : ℕ) (gs : List QGate)
    (Jin Jout Jclock Jprop : ℝ) :
    Matrix (Fin (2 ^ (x.length + m + a + gs.length)))
      (Fin (2 ^ (x.length + m + a + gs.length))) ℂ :=
  (Jin : ℂ) • inputHamiltonian x m a gs.length +
    (Jout : ℂ) • outputHamiltonian (x.length + m + a) gs.length +
    (Jclock : ℂ) • clockHamiltonian (x.length + m + a) gs.length +
      (Jprop : ℂ) • propHamiltonian (x.length + m + a) gs

/-- **Feynman–Kitaev Hamiltonian.** $H_{\mathrm{in}} + H_{\mathrm{out}} + H_{\mathrm{clock}} +
H_{\mathrm{prop}}$ for an input $x$, a witness register of $m$ qubits, $a$ ancilla qubits and a
gate list, on $|x| + m + a$ system qubits followed by one clock qubit per gate. -/
noncomputable def fkHamiltonian (x : List Bool) (m a : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ (x.length + m + a + gs.length)))
      (Fin (2 ^ (x.length + m + a + gs.length))) ℂ :=
  inputHamiltonian x m a gs.length + outputHamiltonian (x.length + m + a) gs.length +
    clockHamiltonian (x.length + m + a) gs.length + propHamiltonian (x.length + m + a) gs

theorem fkHamiltonianWeighted_one (x : List Bool) (m a : ℕ) (gs : List QGate) :
    fkHamiltonianWeighted x m a gs 1 1 1 1 = fkHamiltonian x m a gs := by
  simp [fkHamiltonianWeighted, fkHamiltonian]


/-! ## Supports of the terms -/

private theorem fk_vec0_injective : Function.Injective (![] : Fin 0 → ℕ) := fun i => i.elim0

private theorem fk_vec1_injective (x : ℕ) : Function.Injective ![x] :=
  fun i j _ => Subsingleton.elim i j

private theorem fk_vec2_injective {x y : ℕ} (h : x ≠ y) : Function.Injective ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Support of a clock penalty term.** For $r + 1 < T$ its two addresses $N + r$, $N + r + 1$ are
distinct qubits of the register of $N + T$ qubits. -/
theorem clockTerm_support {N T r : ℕ} (hr : r + 1 < T) :
    Function.Injective (prodAddr N (![] : Fin 0 → ℕ) ![r, r + 1]) ∧
      ∀ i, prodAddr N (![] : Fin 0 → ℕ) ![r, r + 1] i < N + T :=
  ⟨prodAddr_injective fk_vec0_injective (fk_vec2_injective (by omega)) fun i => i.elim0,
    prodAddr_lt (fun i => i.elim0) fun j => by fin_cases j <;> simp <;> omega⟩

/-- **Support of an input term.** For $q < N$ and $T \ge 1$ its addresses $q$ and $N$ are distinct
qubits of the register of $N + T$ qubits. -/
theorem inputTerm_support {N T q : ℕ} (hq : q < N) (hT : 1 ≤ T) :
    Function.Injective (prodAddr N ![q] ![0]) ∧ ∀ i, prodAddr N ![q] ![0] i < N + T :=
  ⟨prodAddr_injective (fk_vec1_injective q) (fk_vec1_injective 0) fun i => by
      fin_cases i; simpa using hq,
    prodAddr_lt (fun i => by fin_cases i; simpa using hq) fun j => by fin_cases j; simp; omega⟩

/-- **Support of the output term.** For $N, T \ge 1$ its addresses $0$ and $N + T - 1$ are distinct
qubits of the register of $N + T$ qubits. -/
theorem outputTerm_support {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) :
    Function.Injective (prodAddr N ![0] ![T - 1]) ∧ ∀ i, prodAddr N ![0] ![T - 1] i < N + T :=
  ⟨prodAddr_injective (fk_vec1_injective 0) (fk_vec1_injective _) fun i => by
      fin_cases i; simp; omega,
    prodAddr_lt (fun i => by fin_cases i; simp; omega) fun j => by fin_cases j; simp; omega⟩

/-- **Support of a propagation term.** For a gate well-formed on $N$ qubits and $1 \le t \le T$,
its addresses (the two gate qubits and the clock window of time $t$ shifted by $N$) are distinct
qubits of the register of $N + T$ qubits, and there are at most $5$ of them. -/
theorem propTerm_support {N T t : ℕ} {g : QGate} (hg : QGateWellFormed N g) (ht : 1 ≤ t)
    (htT : t ≤ T) :
    Function.Injective (prodAddr N (gateAddr g) (windowAddr T t)) ∧
      (∀ i, prodAddr N (gateAddr g) (windowAddr T t) i < N + T) ∧
        2 + (clockWindow T t).length ≤ 5 :=
  ⟨prodAddr_injective (gateAddr_injective hg.1) (windowAddr_injective ht) (gateAddr_lt hg),
    prodAddr_lt (gateAddr_lt hg) (windowAddr_lt ht htT),
    by have := clockWindow_length_le T t; omega⟩

/-! ## Positive semidefiniteness -/

private theorem fk_gram_localKron {k l : ℕ} {A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ}
    {B : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ} (hA : A = Aᴴ * A) (hB : B = Bᴴ * B) :
    localKron A B = (localKron A B)ᴴ * localKron A B := by
  rw [localKron_conjTranspose, localKron_mul, ← hA, ← hB]

theorem clockTerm_posSemidef {N T r : ℕ} (hr : r + 1 < T) : (clockTerm N T r).PosSemidef :=
  embedLocal_posSemidef_of_eq_conjTranspose_mul_self (clockTerm_support hr).1
    (clockTerm_support hr).2
    (fk_gram_localKron (by simp) (localOuter_self_eq_conjTranspose_mul_self _))

theorem inputTerm_posSemidef {N T q : ℕ} (hq : q < N) (hT : 1 ≤ T) (b : Bool) :
    (inputTerm N T q b).PosSemidef :=
  embedLocal_posSemidef_of_eq_conjTranspose_mul_self (inputTerm_support hq hT).1
    (inputTerm_support hq hT).2
    (fk_gram_localKron (localOuter_self_eq_conjTranspose_mul_self _)
      (localOuter_self_eq_conjTranspose_mul_self _))

theorem outputTerm_posSemidef {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) :
    (outputTerm N T).PosSemidef :=
  embedLocal_posSemidef_of_eq_conjTranspose_mul_self (outputTerm_support hN hT).1
    (outputTerm_support hN hT).2
    (fk_gram_localKron (localOuter_self_eq_conjTranspose_mul_self _)
      (localOuter_self_eq_conjTranspose_mul_self _))

/-- **The local propagation operator is half a Gram operator.** For a gate whose matrix $U$
satisfies $U^\dagger U = I$, the local propagation operator equals $\frac12 M^\dagger M$ with
$M = I \otimes |t\rangle\langle t| - U \otimes |t\rangle\langle t-1|$. -/
theorem propLocal_eq {N T t : ℕ} {g : QGate} (hg : QGateWellFormed N g) :
    propLocal T t g = (1 / 2 : ℂ) •
      ((localKron 1 (localOuter (clockPattern T t t) (clockPattern T t t)) -
          localKron (gateLocal g) (localOuter (clockPattern T t t) (clockPattern T t (t - 1))))ᴴ *
        (localKron 1 (localOuter (clockPattern T t t) (clockPattern T t t)) -
          localKron (gateLocal g)
            (localOuter (clockPattern T t t) (clockPattern T t (t - 1))))) := by
  rw [propLocal, Matrix.conjTranspose_sub, localKron_conjTranspose, localKron_conjTranspose,
    Matrix.conjTranspose_one, localOuter_conjTranspose, localOuter_conjTranspose, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, localKron_mul, localKron_mul, localKron_mul, localKron_mul,
    localOuter_mul, localOuter_mul, localOuter_mul, localOuter_mul, ite_eq_left rfl,
    ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, gateLocal_conjTranspose_mul_self hg,
    Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, localKron_add_right]
  congr 1
  abel

theorem propTerm_posSemidef {N T t : ℕ} {g : QGate} (hg : QGateWellFormed N g) (ht : 1 ≤ t)
    (htT : t ≤ T) : (propTerm N T t g).PosSemidef := by
  rw [propTerm, propLocal_eq hg, embedLocal_smul]
  exact (embedLocal_posSemidef_of_eq_conjTranspose_mul_self (propTerm_support hg ht htT).1
    (propTerm_support hg ht htT).2.1 rfl).smul
    (by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.zero_le_real.mpr (by norm_num))

theorem clockHamiltonian_posSemidef (N T : ℕ) : (clockHamiltonian N T).PosSemidef :=
  Matrix.posSemidef_sum _ fun r hr => clockTerm_posSemidef (by simp at hr; omega)

theorem inputHamiltonian_posSemidef (x : List Bool) (m a : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    (inputHamiltonian x m a T).PosSemidef :=
  (Matrix.posSemidef_sum _ fun q _ => inputTerm_posSemidef (by omega) hT _).add
    (Matrix.posSemidef_sum _ fun j hj => inputTerm_posSemidef (by simp at hj; omega) hT _)

theorem outputHamiltonian_posSemidef {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) :
    (outputHamiltonian N T).PosSemidef :=
  outputTerm_posSemidef hN hT

theorem propHamiltonian_posSemidef {N : ℕ} {gs : List QGate} (hgs : ∀ g ∈ gs, QGateWellFormed N g) :
    (propHamiltonian N gs).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ =>
    propTerm_posSemidef (hgs _ (List.getElem_mem i.isLt)) (by omega) i.isLt

private theorem fk_one_le_of_wellFormed {N : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) (hT : 1 ≤ gs.length) : 1 ≤ N := by
  have := (hgs _ (List.getElem_mem (show 0 < gs.length by omega))).2.1
  omega

/-- **The weighted Feynman–Kitaev Hamiltonian is positive semidefinite** for nonnegative weights,
a nonempty gate list and gates well-formed on the $|x| + m + a$ system qubits. -/
theorem fkHamiltonianWeighted_posSemidef {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length)
    {Jin Jout Jclock Jprop : ℝ} (hin : 0 ≤ Jin) (hout : 0 ≤ Jout) (hclock : 0 ≤ Jclock)
    (hprop : 0 ≤ Jprop) :
    (fkHamiltonianWeighted x m a gs Jin Jout Jclock Jprop).PosSemidef :=
  ((((inputHamiltonian_posSemidef x m a hT).smul (Complex.zero_le_real.mpr hin)).add
      ((outputHamiltonian_posSemidef (fk_one_le_of_wellFormed hgs hT) hT).smul
        (Complex.zero_le_real.mpr hout))).add
    ((clockHamiltonian_posSemidef _ _).smul (Complex.zero_le_real.mpr hclock))).add
    ((propHamiltonian_posSemidef hgs).smul (Complex.zero_le_real.mpr hprop))

/-- **The Feynman–Kitaev Hamiltonian is positive semidefinite** for a nonempty gate list of gates
well-formed on the $|x| + m + a$ system qubits. -/
theorem fkHamiltonian_posSemidef {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) :
    (fkHamiltonian x m a gs).PosSemidef := by
  rw [← fkHamiltonianWeighted_one]
  exact fkHamiltonianWeighted_posSemidef hgs hT zero_le_one zero_le_one zero_le_one zero_le_one

/-! ## The legal clock subspace -/

/-- **Legal clock index.** A basis index of $N$ system qubits followed by $T$ clock qubits is legal
when its clock part $\lfloor s / 2^N \rfloor$ is the index $2^t - 1$ of a unary clock state for
some $t \le T$. -/
def IsLegalClock (N T : ℕ) (s : Fin (2 ^ (N + T))) : Prop :=
  ∃ t ≤ T, s.val / 2 ^ N = 2 ^ t - 1

theorem isLegalClock_qubitSplit {N T : ℕ} (p : Fin (2 ^ N)) (q : Fin (2 ^ T)) :
    IsLegalClock N T (qubitSplit N T (p, q)) ↔ ∃ t ≤ T, q.val = 2 ^ t - 1 := by
  have h : (qubitSplit N T (p, q)).val / 2 ^ N = q.val := by
    rw [qubitSplit_apply_val, Nat.add_mul_div_left _ _ (Nat.two_pow_pos N),
      Nat.div_eq_of_lt p.isLt, zero_add]
  simp only [IsLegalClock, h]

/-- **High bits as bits of a quotient.** Bit $N + r$ of $s$ is bit $r$ of
$\lfloor s / 2^N \rfloor$.

Source: derived here. -/
theorem qBit_add_div (N r s : ℕ) : qBit (N + r) s = qBit r (s / 2 ^ N) := by
  apply Fin.ext
  simp only [qBit]
  rw [pow_add, Nat.div_div_eq_div_mul]

private theorem fk_cast_val (b : Fin 2) : (((b : Fin 2).val : ℕ) : ZMod 2) = b := by
  fin_cases b <;> rfl

/-- **The clock Hamiltonian is diagonal.** Its diagonal entry at a basis index $s$ is the number
of positions $r \le T - 2$ at which the clock part of $s$ reads $0$ at clock qubit $r$ and $1$ at
clock qubit $r + 1$. -/
theorem clockHamiltonian_eq_diagonal (N T : ℕ) :
    clockHamiltonian N T = Matrix.diagonal fun s : Fin (2 ^ (N + T)) =>
      (((Finset.range (T - 1)).filter fun r =>
        qBit (N + r) s.val = 0 ∧ qBit (N + r + 1) s.val = 1).card : ℂ) := by
  classical
  have hterm : ∀ r, clockTerm N T r = Matrix.diagonal fun s : Fin (2 ^ (N + T)) =>
      if qBit (N + r) s.val = 0 ∧ qBit (N + r + 1) s.val = 1 then (1 : ℂ) else 0 := by
    intro r
    rw [clockTerm, localOuter_self_eq_diagonal, ← Matrix.diagonal_one, localKron,
      Matrix.diagonal_kronecker_diagonal, Matrix.submatrix_diagonal_equiv, embedLocal_diagonal]
    congr 1
    funext s
    simp only [Function.comp_apply, Fin.appendEquiv_symm_apply, one_mul]
    have hv : (fun j => localBits (prodAddr N (![] : Fin 0 → ℕ) ![r, r + 1]) s.val
        (Fin.natAdd 0 j)) =
          (![(qBit (N + r) s.val : ZMod 2), (qBit (N + r + 1) s.val : ZMod 2)] :
            Fin 2 → ZMod 2) := by
      funext j
      fin_cases j <;> simp only [localBits, prodAddr, Fin.append_right] <;>
        simp [fk_cast_val, add_assoc] <;> rfl
    rw [hv]
    have hiff : (![(qBit (N + r) s.val : ZMod 2), (qBit (N + r + 1) s.val : ZMod 2)] :
        Fin 2 → ZMod 2) = ![0, 1] ↔
        qBit (N + r) s.val = 0 ∧ qBit (N + r + 1) s.val = 1 := by
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h0, h1⟩
        funext j
        fin_cases j
        · exact h0
        · exact h1
    simp only [hiff]
  simp only [clockHamiltonian, hterm]
  ext s t
  rw [Matrix.sum_apply]
  by_cases hst : s = t
  · subst hst
    simp only [Matrix.diagonal_apply_eq]
    rw [Finset.sum_boole]
  · simp [Matrix.diagonal_apply_ne _ hst]

/-- **Kernel of the clock Hamiltonian.** A vector is annihilated by the clock Hamiltonian exactly
when it vanishes at every basis index whose clock part is not a unary clock state. -/
theorem clockHamiltonian_mulVec_eq_zero_iff (N T : ℕ) (v : Fin (2 ^ (N + T)) → ℂ) :
    clockHamiltonian N T *ᵥ v = 0 ↔ ∀ s, ¬ IsLegalClock N T s → v s = 0 := by
  classical
  have hlegal : ∀ s : Fin (2 ^ (N + T)), IsLegalClock N T s ↔
      ((Finset.range (T - 1)).filter fun r =>
        qBit (N + r) s.val = 0 ∧ qBit (N + r + 1) s.val = 1).card = 0 := by
    intro s
    have hq : s.val / 2 ^ N < 2 ^ T := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos N), ← pow_add, Nat.add_comm T N]
      exact s.isLt
    have h := forall_not_forbidden_iff_exists_unary T ⟨s.val / 2 ^ N, hq⟩
    have hbits : ∀ r, (qBit (N + r) s.val = 0 ∧ qBit (N + r + 1) s.val = 1) ↔
        (qBit r (s.val / 2 ^ N) = 0 ∧ qBit (r + 1) (s.val / 2 ^ N) = 1) := by
      intro r
      rw [add_assoc, qBit_add_div, qBit_add_div]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    change (∃ t ≤ T, (⟨s.val / 2 ^ N, hq⟩ : Fin (2 ^ T)).val = 2 ^ t - 1) ↔ _
    rw [← h]
    constructor
    · intro h' r hr
      rw [Finset.mem_range] at hr
      rw [hbits]
      exact h' r (by omega)
    · intro h' r hr
      have := h' (Finset.mem_range.mpr (by omega : r < T - 1))
      rwa [hbits] at this
  rw [clockHamiltonian_eq_diagonal]
  constructor
  · intro h s hs
    have := congrFun h s
    rw [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd ((hlegal s).mpr (by exact_mod_cast h1)) hs
    · exact h1
  · intro h
    funext s
    rw [Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hs : IsLegalClock N T s
    · rw [(hlegal s).mp hs, Nat.cast_zero, zero_mul]
    · rw [h s hs, mul_zero]

-- An `if` of unary clock states vanishes at a basis index that is not unary.
private theorem fk_ite_clockState_eq_zero {T r : ℕ} (hr : r ≤ T) {q : Fin (2 ^ T)}
    (hq : ¬ ∃ t ≤ T, q.val = 2 ^ t - 1) (c : Prop) [Decidable c] :
    (if c then clockState T r else 0) q = 0 := by
  split_ifs
  · simp only [clockState]
    exact ite_eq_right fun h => hq ⟨r, hr, h⟩
  · rfl

/-- **A propagation term maps the legal subspace into itself**, entrywise: its entry at a
non-legal row index and a legal column index is $0$. -/
theorem propTerm_apply_eq_zero {N T t : ℕ} (g : QGate) (ht : 1 ≤ t) (htT : t ≤ T)
    (hgN : ∀ i, gateAddr g i < N) {s u : Fin (2 ^ (N + T))} (hs : ¬ IsLegalClock N T s)
    (hu : IsLegalClock N T u) : propTerm N T t g s u = 0 := by
  obtain ⟨⟨p, q⟩, rfl⟩ := (qubitSplit N T).surjective s
  obtain ⟨⟨p', q'⟩, rfl⟩ := (qubitSplit N T).surjective u
  rw [isLegalClock_qubitSplit] at hs hu
  obtain ⟨t', ht', hq'⟩ := hu
  have hcol : ∀ M : Matrix (Fin (2 ^ T)) (Fin (2 ^ T)) ℂ, M q q' = (M *ᵥ clockState T t') q := by
    intro M
    rw [mulVec_clockState_apply ht']
    congr 1
    exact Fin.ext hq'
  have hB1 : embedLocal T (windowAddr T t)
      (localOuter (clockPattern T t t) (clockPattern T t t) +
        localOuter (clockPattern T t (t - 1)) (clockPattern T t (t - 1))) q q' = 0 := by
    rw [hcol (embedLocal T (windowAddr T t) _), embedLocal_add, Matrix.add_mulVec, Pi.add_apply,
      windowProj_mulVec_clockState ht htT ht', windowProjPrev_mulVec_clockState ht htT ht',
      fk_ite_clockState_eq_zero htT hs, fk_ite_clockState_eq_zero (by omega) hs, add_zero]
  have hB2 : embedLocal T (windowAddr T t)
      (localOuter (clockPattern T t t) (clockPattern T t (t - 1))) q q' = 0 := by
    rw [hcol (embedLocal T (windowAddr T t) _), windowTrans_mulVec_clockState ht htT ht',
      fk_ite_clockState_eq_zero htT hs]
  have hB3 : embedLocal T (windowAddr T t)
      (localOuter (clockPattern T t (t - 1)) (clockPattern T t t)) q q' = 0 := by
    rw [hcol (embedLocal T (windowAddr T t) _), windowTransAdj_mulVec_clockState ht htT ht',
      fk_ite_clockState_eq_zero (by omega) hs]
  rw [propTerm, propLocal, embedLocal_smul, embedLocal_sub, embedLocal_sub, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.sub_apply, embedLocal_prodAddr_qubitSplit hgN,
    embedLocal_prodAddr_qubitSplit hgN, embedLocal_prodAddr_qubitSplit hgN, hB1, hB2, hB3]
  simp

/-- **The propagation Hamiltonian preserves the legal subspace.** For gates well-formed on $N$
system qubits, if a vector vanishes at every non-legal basis index, so does its image under the
propagation Hamiltonian. -/
theorem propHamiltonian_mulVec_legal {N : ℕ} {gs : List QGate} (hgs : ∀ g ∈ gs, QGateWellFormed N g)
    {v : Fin (2 ^ (N + gs.length)) → ℂ} (hv : ∀ s, ¬ IsLegalClock N gs.length s → v s = 0) :
    ∀ s, ¬ IsLegalClock N gs.length s → (propHamiltonian N gs *ᵥ v) s = 0 := by
  intro s hs
  rw [propHamiltonian, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : IsLegalClock N gs.length u
  · rw [propTerm_apply_eq_zero (t := i.val + 1) gs[i] (by omega) i.isLt
      (gateAddr_lt (hgs _ (List.getElem_mem i.isLt))) hs hu, zero_mul]
  · rw [hv u hu, mul_zero]

end Cslib.Complexity.Classes.QMA.FeynmanKitaev
