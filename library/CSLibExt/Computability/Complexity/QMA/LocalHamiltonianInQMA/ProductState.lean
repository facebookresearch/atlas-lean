/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QMA.EnergyTest.IndexRegister
public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Clock
import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis

/-!
# Local operators on product states

A QMA verifier for the 2-local Hamiltonian problem tests its witness inside the register of the
input, the witness and clean ancillas. This file collects the facts about product states that the
verifier needs.

* A local operator whose qubits all lie in the low part of a register acts on a product state
  through the low factor only, and one whose qubits all lie in the high part acts through the
  high factor only (`embedLocal_mulVec_tensorProd_low`, `embedLocal_mulVec_tensorProd_high`).
* The Pauli expectation of a string on the witness qubits, in the product of the input basis
  state, a witness $\psi$ and the all-zero ancilla state, is the expectation of the same string,
  shifted down by the input length, in $\psi$ (`pauliExpect_inputWitnessZero`).
* Splitting the all-zero ancilla register into two all-zero registers does not change the
  acceptance probability of a circuit (`acceptProb_initState_split`).
* A tensor product with the all-zero state vanishes wherever a qubit of the zero factor reads $1$
  (`tensorProd_zeroState_eq_zero_of_qBit`).

Sources: M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
University Press, 2000, Chapter 2 (tensor products); A. Y. Kitaev, A. H. Shen and M. N. Vyalyi,
Classical and Quantum Computation, American Mathematical Society, 2002, Chapter 14.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian

set_option autoImplicit false

open scoped Matrix
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Cslib.Complexity.Classes.QMA.EnergyTest

section Embed

variable {p r k : ℕ}

/-- **Entries of a low local operator.** If every addressed qubit is below $p$, the embedding of a
local operator into $p + r$ qubits has, at split indices $(v, u)$ and $(v', u')$ with low parts
$u, u'$, the entry of its embedding into $p$ qubits at $(u, u')$ if $v = v'$, and $0$ otherwise. -/
theorem embedLocal_joinIdx_low {addr : Fin k → ℕ} (haddr : ∀ i, addr i < p)
    (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (v v' : Fin (2 ^ r))
    (u u' : Fin (2 ^ p)) :
    embedLocal (p + r) addr A (joinIdx v u) (joinIdx v' u') =
      embedLocal p addr A u u' * (if v = v' then 1 else 0) := by
  have hbits : ∀ (v : Fin (2 ^ r)) (u : Fin (2 ^ p)),
      localBits addr (joinIdx v u).val = localBits addr u.val := by
    intro v u
    funext i
    simp only [localBits, qBit_joinIdx_low v u (haddr i)]
  have hag : (∀ q : ℕ, (∀ i, addr i ≠ q) →
        qBit q (joinIdx v u).val = qBit q (joinIdx v' u').val) ↔
      (∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q u.val = qBit q u'.val) ∧ v = v' := by
    constructor
    · intro h
      refine ⟨fun q hq => ?_, fin_eq_of_qBit_eq fun j _ => ?_⟩
      · by_cases hqp : q < p
        · have := h q hq
          rwa [qBit_joinIdx_low v u hqp, qBit_joinIdx_low v' u' hqp] at this
        · rw [qBit_eq_zero_of_lt_two_pow _ u.isLt (not_lt.mp hqp),
            qBit_eq_zero_of_lt_two_pow _ u'.isLt (not_lt.mp hqp)]
      · have := h (p + j) fun i _ => by have := haddr i; omega
        rwa [qBit_joinIdx_high, qBit_joinIdx_high] at this
    · rintro ⟨h, rfl⟩ q hq
      by_cases hqp : q < p
      · rw [qBit_joinIdx_low v u hqp, qBit_joinIdx_low v u' hqp]
        exact h q hq
      · obtain ⟨j, rfl⟩ : ∃ j, q = p + j := ⟨q - p, by omega⟩
        rw [qBit_joinIdx_high, qBit_joinIdx_high]
  simp only [embedLocal, hbits]
  by_cases h1 : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q u.val = qBit q u'.val
  · by_cases h2 : v = v'
    · rw [ite_eq_left (hag.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right fun h => h2 (hag.mp h).2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h => h1 (hag.mp h).1, ite_eq_right h1, zero_mul]

/-- **Entries of a high local operator.** The embedding into $p + r$ qubits of a local operator at
the addresses $p + a_i$ has, at split indices $(v, u)$ and $(v', u')$, the entry of its embedding
at the addresses $a_i$ into $r$ qubits at $(v, v')$ if $u = u'$, and $0$ otherwise. -/
theorem embedLocal_joinIdx_high (addr : Fin k → ℕ)
    (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (v v' : Fin (2 ^ r))
    (u u' : Fin (2 ^ p)) :
    embedLocal (p + r) (fun i => p + addr i) A (joinIdx v u) (joinIdx v' u') =
      (if u = u' then 1 else 0) * embedLocal r addr A v v' := by
  have hbits : ∀ (v : Fin (2 ^ r)) (u : Fin (2 ^ p)),
      localBits (fun i => p + addr i) (joinIdx v u).val = localBits addr v.val := by
    intro v u
    funext i
    simp only [localBits, qBit_joinIdx_high]
  have hag : (∀ q : ℕ, (∀ i, p + addr i ≠ q) →
        qBit q (joinIdx v u).val = qBit q (joinIdx v' u').val) ↔
      u = u' ∧ (∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q v.val = qBit q v'.val) := by
    constructor
    · intro h
      refine ⟨fin_eq_of_qBit_eq fun j hj => ?_, fun q hq => ?_⟩
      · have := h j fun i _ => by omega
        rwa [qBit_joinIdx_low v u hj, qBit_joinIdx_low v' u' hj] at this
      · have := h (p + q) fun i hi => hq i (by omega)
        rwa [qBit_joinIdx_high, qBit_joinIdx_high] at this
    · rintro ⟨rfl, h⟩ q hq
      by_cases hqp : q < p
      · rw [qBit_joinIdx_low v u hqp, qBit_joinIdx_low v' u hqp]
      · obtain ⟨j, rfl⟩ : ∃ j, q = p + j := ⟨q - p, by omega⟩
        rw [qBit_joinIdx_high, qBit_joinIdx_high]
        exact h j fun i hi => hq i (by omega)
  simp only [embedLocal, hbits]
  by_cases h2 : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q v.val = qBit q v'.val
  · by_cases h1 : u = u'
    · rw [ite_eq_left (hag.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, one_mul]
    · rw [ite_eq_right fun h => h1 (hag.mp h).1, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right fun h => h2 (hag.mp h).2, ite_eq_right h2, mul_zero]

/-- **A low local operator acts on the low factor.** If every addressed qubit is below $p$, the
embedding $A_{p+r}$ of $A$ into $p + r$ qubits satisfies
$A_{p+r} (\varphi \otimes \chi) = (A_p \varphi) \otimes \chi$. -/
theorem embedLocal_mulVec_tensorProd_low {addr : Fin k → ℕ} (haddr : ∀ i, addr i < p)
    (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (φ : Fin (2 ^ p) → ℂ)
    (χ : Fin (2 ^ r) → ℂ) :
    embedLocal (p + r) addr A *ᵥ tensorProd φ χ = tensorProd (embedLocal p addr A *ᵥ φ) χ := by
  funext s
  obtain ⟨v, u, rfl⟩ := exists_joinIdx s
  rw [tensorProd_joinIdx]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_joinIdx, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [embedLocal_joinIdx_low haddr, tensorProd_joinIdx]
  rw [Finset.sum_eq_single v]
  · simp only [ite_true]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **A high local operator acts on the high factor.** The embedding of $A$ at the addresses
$p + a_i$ into $p + r$ qubits maps $\varphi \otimes \chi$ to $\varphi \otimes (A_r \chi)$, where
$A_r$ is the embedding of $A$ at the addresses $a_i$ into $r$ qubits. -/
theorem embedLocal_mulVec_tensorProd_high (addr : Fin k → ℕ)
    (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (φ : Fin (2 ^ p) → ℂ)
    (χ : Fin (2 ^ r) → ℂ) :
    embedLocal (p + r) (fun i => p + addr i) A *ᵥ tensorProd φ χ =
      tensorProd φ (embedLocal r addr A *ᵥ χ) := by
  funext s
  obtain ⟨v, u, rfl⟩ := exists_joinIdx s
  rw [tensorProd_joinIdx]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_joinIdx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  simp only [embedLocal_joinIdx_high, tensorProd_joinIdx]
  rw [Finset.sum_eq_single u]
  · simp only [ite_true]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **Inner products of product states factor.**
$\langle \varphi \otimes \chi, \varphi' \otimes \chi' \rangle =
\langle \varphi, \varphi' \rangle \langle \chi, \chi' \rangle$. -/
theorem star_tensorProd_dotProduct (φ φ' : Fin (2 ^ p) → ℂ) (χ χ' : Fin (2 ^ r) → ℂ) :
    star (tensorProd φ χ) ⬝ᵥ tensorProd φ' χ' = (star φ ⬝ᵥ φ') * (star χ ⬝ᵥ χ') := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_joinIdx, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [tensorProd_joinIdx, tensorProd_joinIdx, star_mul']
  ring

end Embed

/-- **The inner product of a vector with itself is its squared norm.** -/
theorem star_dotProduct_self {m : ℕ} (ψ : Fin (2 ^ m) → ℂ) :
    star ψ ⬝ᵥ ψ = ((sqNorm ψ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [sqNorm_eq_re_star_dotProduct, Complex.ofReal_re]
  · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- **Pauli expectations on the witness register.** Let $x$ be an input of length $n$, let
$i, j < M$, and let $\psi$ be a vector on $M$ qubits. In the product of the basis state of $x$, the
witness $\psi$ and the all-zero state on $a$ qubits, the expectation of a two-qubit Pauli string
at the qubits $n + i$ and $n + j$ equals its expectation at the qubits $i$ and $j$ in $\psi$. -/
theorem pauliExpect_inputWitnessZero (x : List Bool) {M a i j : ℕ} (hi : i < M) (hj : j < M)
    (α β : Fin 2 → ZMod 2) (ψ : Fin (2 ^ M) → ℂ) :
    pauliExpect ![x.length + i, x.length + j] α β
        (tensorProd (tensorProd (basisState x) ψ) (zeroState a)) =
      pauliExpect ![i, j] α β ψ := by
  unfold pauliExpect pauliEmb
  have hlow : ∀ q, (![x.length + i, x.length + j] : Fin 2 → ℕ) q < x.length + M := by
    intro q
    fin_cases q <;> simp <;> omega
  rw [embedLocal_mulVec_tensorProd_low hlow, star_tensorProd_dotProduct,
    star_dotProduct_self (zeroState a), sqNorm_zeroState]
  have haddr : (![x.length + i, x.length + j] : Fin 2 → ℕ) =
      fun q => x.length + (![i, j] : Fin 2 → ℕ) q := by
    funext q
    fin_cases q <;> rfl
  rw [haddr, embedLocal_mulVec_tensorProd_high, star_tensorProd_dotProduct,
    star_dotProduct_self (basisState x), sqNorm_basisState]
  simp

/-- **Identity labels have expectation the squared norm.** -/
theorem pauliExpect_zero_zero {N k : ℕ} (addr : Fin k → ℕ) (ψ : Fin (2 ^ N) → ℂ) :
    pauliExpect addr 0 0 ψ = sqNorm ψ := by
  unfold pauliExpect
  rw [pauliEmb_zero_zero, Matrix.one_mulVec, sqNorm_eq_re_star_dotProduct]

/-! ### The all-zero ancilla register -/

/-- **Amplitudes of a product with the all-zero state.** The product $\varphi \otimes |0\rangle$
of a vector $\varphi$ on $p$ qubits with the all-zero state is $\varphi(s)$ at every index
$s < 2^p$ and $0$ above. -/
theorem tensorProd_zeroState_apply {p a : ℕ} (φ : Fin (2 ^ p) → ℂ) (s : Fin (2 ^ (p + a))) :
    tensorProd φ (zeroState a) s = if h : s.val < 2 ^ p then φ ⟨s.val, h⟩ else 0 := by
  unfold tensorProd zeroState
  by_cases h : s.val < 2 ^ p
  · rw [dite_eq_left h]
    have hdiv : s.val / 2 ^ p = 0 := Nat.div_eq_of_lt h
    simp only [hdiv, ite_true, mul_one]
    exact congrArg φ (Fin.ext (Nat.mod_eq_of_lt h))
  · rw [dite_eq_right h]
    have hdiv : s.val / 2 ^ p ≠ 0 := by
      intro h0
      rw [Nat.div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact absurd h0 (by positivity)
      · exact h h0
    simp only [hdiv, ite_false, mul_zero]

/-- **A set qubit bounds the index from below.** If qubit $q$ of the index $s$ is $1$, then
$2^q \le s$. -/
theorem two_pow_le_of_qBit_eq_one {q s : ℕ} (h : qBit q s = 1) : 2 ^ q ≤ s := by
  by_contra hlt
  have h0 : s / 2 ^ q = 0 := Nat.div_eq_of_lt (not_le.mp hlt)
  have h1 := congrArg Fin.val h
  simp [qBit, h0] at h1

/-- **A product with the all-zero state vanishes where a zero qubit is set.** If qubit $q \ge p$
of an index $s$ reads $1$, the amplitude of $\varphi \otimes |0\rangle$ at $s$ is $0$. -/
theorem tensorProd_zeroState_eq_zero_of_qBit {p a : ℕ} (φ : Fin (2 ^ p) → ℂ)
    (s : Fin (2 ^ (p + a))) {q : ℕ} (hq : p ≤ q) (h : qBit q s.val = 1) :
    tensorProd φ (zeroState a) s = 0 := by
  rw [tensorProd_zeroState_apply, dite_eq_right]
  have h1 := two_pow_le_of_qBit_eq_one h
  have h2 : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  omega

/-- **Acceptance depends only on the amplitudes.** Circuits on equal numbers of qubits, applied to
vectors with equal amplitudes at equal indices, accept with equal probability. -/
theorem acceptProb_applyCircuit_congr {N N' : ℕ} (hN : N = N') (G : List QGate)
    {φ : Fin (2 ^ N) → ℂ} {φ' : Fin (2 ^ N') → ℂ}
    (h : ∀ (s : Fin (2 ^ N)) (s' : Fin (2 ^ N')), s.val = s'.val → φ s = φ' s') :
    acceptProb (applyCircuit N G φ) = acceptProb (applyCircuit N' G φ') := by
  subst hN
  rw [show φ = φ' from funext fun s => h s s rfl]

/-- **Splitting the ancilla register.** If $A = a_1 + a_2$ ancilla qubits are split into two
all-zero registers of $a_1$ and $a_2$ qubits, the initial state of a QMA verifier on the input $x$
and the witness $\psi$ becomes $((|x\rangle \otimes \psi) \otimes |0^{a_1}\rangle) \otimes
|0^{a_2}\rangle$, and every circuit accepts it with the same probability. -/
theorem acceptProb_initState_split (x : List Bool) {M A a₁ a₂ : ℕ}
    (h : x.length + M + A = x.length + M + a₁ + a₂) (G : List QGate) (ψ : Fin (2 ^ M) → ℂ) :
    acceptProb (applyCircuit (x.length + M + A) G (initState x M A ψ)) =
      acceptProb (applyCircuit (x.length + M + a₁ + a₂) G
        (tensorProd (tensorProd (tensorProd (basisState x) ψ) (zeroState a₁))
          (zeroState a₂))) := by
  refine acceptProb_applyCircuit_congr h G fun s s' hss => ?_
  unfold initState
  rw [tensorProd_zeroState_apply, tensorProd_zeroState_apply]
  by_cases h1 : s.val < 2 ^ (x.length + M)
  · have h2 : s'.val < 2 ^ (x.length + M + a₁) := by
      have : 2 ^ (x.length + M) ≤ 2 ^ (x.length + M + a₁) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [dite_eq_left h1, dite_eq_left h2, tensorProd_zeroState_apply,
      dite_eq_left (show s'.val < 2 ^ (x.length + M) by omega)]
    exact congrArg _ (Fin.ext hss)
  · rw [dite_eq_right h1]
    by_cases h2 : s'.val < 2 ^ (x.length + M + a₁)
    · rw [dite_eq_left h2, tensorProd_zeroState_apply,
        dite_eq_right (show ¬ s'.val < 2 ^ (x.length + M) by omega)]
    · rw [dite_eq_right h2]

end Cslib.Complexity.Classes.QMA.LocalHamiltonian
