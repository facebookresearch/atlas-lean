/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Hamiltonian
public import CSLibExt.Computability.Complexity.QMA.Definitions
import CSLibExt.Computability.Complexity.QMA.AcceptanceOperator

/-!
# Completeness of the Feynman–Kitaev construction

For a verifier $g_1, \dots, g_T$ with $T \ge 1$ gates well-formed on $N = |x| + m + a$ qubits and
a unit witness $\psi$, let $\xi$ be the initial verifier state and
$\eta = (T + 1)^{-1/2} \sum_{t = 0}^{T} (g_t \cdots g_1 \xi) \otimes |t\rangle$ the history
state (`historyState`). Then $\eta$ is a unit vector, the input, clock and propagation
Hamiltonians annihilate it, and its output energy is $(1 - p) / (T + 1)$, where $p$ is the
acceptance probability of the verifier on $\psi$ (`historyState_energies`). Hence its energy
under the Feynman–Kitaev Hamiltonian is $(1 - p) / (T + 1)$
(`historyState_fkHamiltonian_energy`), and $J_{\mathrm{out}} (1 - p) / (T + 1)$ under the weighted
Hamiltonian.

The file also records the action of each term on product states $\varphi \otimes |s\rangle$
with a unary clock, which the soundness analysis reuses.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the
local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097 (arXiv:quant-ph/0406180),
Section 2.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates Cslib.Complexity.Classes.QMA

/-! ## Vector identities -/

/-- **Tensoring with the zero vector.** The tensor product of a state with the zero vector is
zero. -/
theorem tensorProd_zero_right {N T : ℕ} (φ : Fin (2 ^ N) → ℂ) :
    tensorProd φ (0 : Fin (2 ^ T) → ℂ) = 0 := by
  funext s
  simp [tensorProd]

private theorem fk_tensorProd_zero_left {N T : ℕ} (χ : Fin (2 ^ T) → ℂ) :
    tensorProd (0 : Fin (2 ^ N) → ℂ) χ = 0 := by
  funext s
  simp [tensorProd]

private theorem fk_star_dotProduct_acceptProjector {N : ℕ} (v : Fin (2 ^ N) → ℂ) :
    star v ⬝ᵥ (acceptProjector N *ᵥ v) = (acceptProb v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, acceptProjector, Matrix.mulVec_diagonal, acceptProb,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [one_mul, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  · simp

/-- **Clock states are orthonormal.** For $s' \le T$, the inner product of the clock states with
$s$ and $s'$ ones is $1$ when $s = s'$ and $0$ otherwise.

Source: derived here. -/
theorem clockState_dotProduct {T s s' : ℕ} (hs' : s' ≤ T) :
    star (clockState T s) ⬝ᵥ clockState T s' = if s = s' then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single ⟨2 ^ s' - 1, two_pow_sub_one_lt_two_pow hs'⟩]
  · have hinj : 2 ^ s' - 1 = 2 ^ s - 1 ↔ s = s' := by
      constructor
      · intro h
        have h1 := Nat.one_le_two_pow (n := s)
        have h2 := Nat.one_le_two_pow (n := s')
        exact (Nat.pow_right_injective le_rfl (show 2 ^ s' = 2 ^ s by omega)).symm
      · rintro rfl
        rfl
    simp only [clockState, hinj]
    split_ifs <;> simp
  · intro u _ hu
    simp only [clockState]
    rw [ite_eq_right fun (h : u.val = 2 ^ s' - 1) => hu (Fin.ext h), mul_zero]
  · simp

/-! ## The initial state -/

/-- **Low bits survive reduction modulo a power of two.** For $r < k$, bit $r$ of
$u \bmod 2^k$ is bit $r$ of $u$.

Source: derived here. -/
theorem qBit_mod_two_pow {k r : ℕ} (u : ℕ) (hr : r < k) :
    qBit r (u % 2 ^ k) = qBit r u := by
  conv_rhs => rw [← Nat.mod_add_div u (2 ^ k)]
  exact (qBit_add_two_pow_mul_low _ _ hr).symm

/-- **Bits of the index of a bit string.** For a bit string $x$ and a position $q < |x|$, bit $q$
of the basis index of $x$ is $x_q$.

Source: derived here. -/
theorem qBit_qNumOf (x : List Bool) (q : ℕ) (hq : q < x.length) :
    qBit q (qNumOf x) = if x[q] then 1 else 0 := by
  induction x generalizing q with
  | nil => simp at hq
  | cons b rest ih =>
    cases q with
    | zero =>
      apply Fin.ext
      cases b <;> simp [qBit, qNumOf]
    | succ q =>
      have hq' : q < rest.length := by simpa using hq
      rw [List.getElem_cons_succ, ← ih q hq']
      apply Fin.ext
      have h2 : ((if b then 1 else 0) + 2 * qNumOf rest) / 2 = qNumOf rest := by
        split_ifs <;> omega
      simp only [qBit, qNumOf, pow_succ']
      rw [← Nat.div_div_eq_div_mul, h2]

/-- **Input bits of the initial state.** The initial verifier state vanishes at every basis index
whose input qubit $q < |x|$ differs from $x_q$. -/
theorem initState_eq_zero_of_qBit_ne_input {x : List Bool} {m a : ℕ} (ψ : Fin (2 ^ m) → ℂ)
    (u : Fin (2 ^ (x.length + m + a))) {q : ℕ} (hq : q < x.length)
    (h : qBit q u.val ≠ if x[q] then 1 else 0) : initState x m a ψ u = 0 := by
  simp only [initState, tensorProd, basisState]
  rw [ite_eq_right fun h' => h ?_, zero_mul, zero_mul]
  rw [← qBit_qNumOf x q hq, ← h', qBit_mod_two_pow _ hq,
    qBit_mod_two_pow _ (by omega)]

/-- **Ancilla bits of the initial state.** The initial verifier state vanishes at every basis
index whose ancilla qubit $|x| + m + j$, $j < a$, is not $0$. -/
theorem initState_eq_zero_of_qBit_ne_ancilla {x : List Bool} {m a : ℕ} (ψ : Fin (2 ^ m) → ℂ)
    (u : Fin (2 ^ (x.length + m + a))) {j : ℕ}
    (h : qBit (x.length + m + j) u.val ≠ 0) : initState x m a ψ u = 0 := by
  simp only [initState, tensorProd, zeroState]
  rw [ite_eq_right fun h' => h ?_, mul_zero]
  have hu : u.val < 2 ^ (x.length + m) := by
    rw [← Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    exact h'
  exact qBit_eq_zero_of_lt_two_pow _ hu (by omega)

/-! ## Action of the terms on product states with a unary clock -/

/-- **The output projector on the system.** The projector onto $0$ at qubit $0$ is
$I - \Pi$, where $\Pi$ is the accepting projector. -/
theorem embedLocal_outputProj (N : ℕ) :
    embedLocal N ![0] (localOuter ![0] ![0]) = 1 - acceptProjector N := by
  rw [localOuter_self_eq_diagonal, embedLocal_diagonal, acceptProjector, ← Matrix.diagonal_one,
    Matrix.diagonal_sub]
  congr 1
  funext s
  have hiff : localBits ![0] s.val = ![0] ↔ qBit 0 s.val ≠ 1 := by
    constructor
    · intro h h1
      have := congrFun h 0
      simp only [localBits, Matrix.cons_val_zero, h1] at this
      exact absurd this (by decide)
    · intro h
      funext i
      fin_cases i
      rcases Fin.exists_fin_two.mp ⟨qBit 0 s.val, rfl⟩ with h0 | h1
      · simp [localBits, h0]
      · exact absurd h1 h
  by_cases h : qBit 0 s.val = 1
  · rw [ite_eq_right (fun h' => hiff.mp h' h), ite_eq_left h, sub_self]
  · rw [ite_eq_left (hiff.mpr h), ite_eq_right h, sub_zero]

/-- **Action of a propagation term.** For a gate $g$ well-formed on $N$ qubits with gate matrix
$G$, times $1 \le t \le T$ and $s \le T$, the propagation term of time $t$ maps
$\varphi \otimes |s\rangle$ to $\frac12 (\varphi \otimes |t\rangle - G^\dagger \varphi \otimes
|t-1\rangle)$ if $s = t$, to $\frac12 (\varphi \otimes |t-1\rangle - G \varphi \otimes |t\rangle)$
if $s = t - 1$, and to $0$ otherwise, where $|s\rangle$ is the unary clock state at time $s$. -/
theorem propTerm_mulVec_tensorProd_clockState {N T t s : ℕ} {g : QGate}
    (hg : QGateWellFormed N g) (ht : 1 ≤ t) (htT : t ≤ T) (hs : s ≤ T)
    (φ : Fin (2 ^ N) → ℂ) :
    propTerm N T t g *ᵥ tensorProd φ (clockState T s) =
      if s = t then
        (1 / 2 : ℂ) • (tensorProd φ (clockState T t) -
          tensorProd ((gateMatrix N g)ᴴ *ᵥ φ) (clockState T (t - 1)))
      else if s = t - 1 then
        (1 / 2 : ℂ) • (tensorProd φ (clockState T (t - 1)) -
          tensorProd (gateMatrix N g *ᵥ φ) (clockState T t))
      else 0 := by
  have hgN := gateAddr_lt hg
  rw [propTerm, propLocal, embedLocal_smul, embedLocal_sub, embedLocal_sub, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.sub_mulVec, embedLocal_prodAddr_mulVec_tensorProd hgN,
    embedLocal_prodAddr_mulVec_tensorProd hgN, embedLocal_prodAddr_mulVec_tensorProd hgN,
    embedLocal_one, Matrix.one_mulVec, ← embedLocal_conjTranspose, embedLocal_gateLocal,
    embedLocal_add, Matrix.add_mulVec, windowProj_mulVec_clockState ht htT hs,
    windowProjPrev_mulVec_clockState ht htT hs, windowTrans_mulVec_clockState ht htT hs,
    windowTransAdj_mulVec_clockState ht htT hs]
  have h1 : t ≠ t - 1 := by omega
  have h2 : t - 1 ≠ t := by omega
  by_cases hst : s = t
  · subst hst
    simp [h1, tensorProd_zero_right]
  · by_cases hst' : s = t - 1
    · subst hst'
      simp [h2, tensorProd_zero_right]
    · simp [hst, hst', tensorProd_zero_right]

/-- **Action of an input term.** For $q < N$ and $s \le T$, the input term at system qubit $q$ maps
$\varphi \otimes |s\rangle$ to $(P \varphi) \otimes |0\rangle$ if $s = 0$ and to $0$ otherwise,
where $P$ is the projector onto the wrong value of qubit $q$. -/
theorem inputTerm_mulVec_tensorProd_clockState {N T q s : ℕ} (hq : q < N) (hs : s ≤ T) (b : Bool)
    (φ : Fin (2 ^ N) → ℂ) :
    inputTerm N T q b *ᵥ tensorProd φ (clockState T s) =
      tensorProd (embedLocal N ![q] (localOuter ![if b then 0 else 1] ![if b then 0 else 1]) *ᵥ φ)
        (if s = 0 then clockState T 0 else 0) := by
  rw [inputTerm, embedLocal_prodAddr_mulVec_tensorProd (fun i => by fin_cases i; simpa using hq),
    firstClockZero_mulVec_clockState hs]

/-- **Action of a clock penalty term.** Every clock penalty term annihilates
$\varphi \otimes |s\rangle$ for $s \le T$. -/
theorem clockTerm_mulVec_tensorProd_clockState {N T r s : ℕ} (hs : s ≤ T)
    (φ : Fin (2 ^ N) → ℂ) : clockTerm N T r *ᵥ tensorProd φ (clockState T s) = 0 := by
  rw [clockTerm, embedLocal_prodAddr_mulVec_tensorProd (fun i => i.elim0),
    clockPairForbidden_mulVec_clockState hs, tensorProd_zero_right]

/-- **Action of the output term.** For $N, T \ge 1$ and $s \le T$, the output term maps
$\varphi \otimes |s\rangle$ to $((I - \Pi) \varphi) \otimes |T\rangle$ if $s = T$ and to $0$
otherwise, where $\Pi$ is the accepting projector. -/
theorem outputTerm_mulVec_tensorProd_clockState {N T s : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hs : s ≤ T) (φ : Fin (2 ^ N) → ℂ) :
    outputTerm N T *ᵥ tensorProd φ (clockState T s) =
      tensorProd ((1 - acceptProjector N) *ᵥ φ) (if s = T then clockState T T else 0) := by
  rw [outputTerm, embedLocal_prodAddr_mulVec_tensorProd (fun i => by fin_cases i; simp; omega),
    lastClockOne_mulVec_clockState hT hs, embedLocal_outputProj]

/-! ## The history state -/

/-- **History state.** For an input $x$, a witness register of $m$ qubits, $a$ ancilla qubits, a
gate list $g_1, \dots, g_T$ and a witness $\psi$, the state
$\frac{1}{\sqrt{T + 1}} \sum_{t = 0}^{T} (g_t \cdots g_1 \xi) \otimes |t\rangle$ on $|x| + m + a$
system qubits followed by $T$ clock qubits, where $\xi$ is the initial verifier state and
$|t\rangle$ the unary clock state at time $t$, on the high-order qubits. -/
noncomputable def historyState (x : List Bool) (m a : ℕ) (gs : List QGate)
    (ψ : Fin (2 ^ m) → ℂ) : Fin (2 ^ (x.length + m + a + gs.length)) → ℂ :=
  (((Real.sqrt (gs.length + 1))⁻¹ : ℝ) : ℂ) •
    ∑ t ∈ Finset.range (gs.length + 1),
      tensorProd (applyCircuit (x.length + m + a) (gs.take t) (initState x m a ψ))
        (clockState gs.length t)

section History

variable {x : List Bool} {m a : ℕ} {gs : List QGate}

private theorem fk_prefix_succ (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (ψ : Fin (2 ^ m) → ℂ) (i : Fin gs.length) :
    applyCircuit (x.length + m + a) (gs.take (i.val + 1)) (initState x m a ψ) =
      gateMatrix (x.length + m + a) gs[i] *ᵥ
        applyCircuit (x.length + m + a) (gs.take i.val) (initState x m a ψ) := by
  rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
    applyCircuit_append]
  exact applyGate_eq_gateMatrix_mulVec (hgs _ (List.getElem_mem i.isLt)) _

private theorem fk_gate_adj {N : ℕ} {g : QGate} (hg : QGateWellFormed N g)
    (φ : Fin (2 ^ N) → ℂ) : (gateMatrix N g)ᴴ *ᵥ (gateMatrix N g *ᵥ φ) = φ := by
  have h := gateMatrix_mem_unitaryGroup hg
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private theorem fk_star_historyState_dotProduct (ψ : Fin (2 ^ m) → ℂ)
    (w : Fin (2 ^ (x.length + m + a + gs.length)) → ℂ) :
    star (historyState x m a gs ψ) ⬝ᵥ w =
      (((Real.sqrt (gs.length + 1))⁻¹ : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (gs.length + 1),
          star (tensorProd (applyCircuit (x.length + m + a) (gs.take t) (initState x m a ψ))
            (clockState gs.length t)) ⬝ᵥ w := by
  rw [historyState, star_smul, star_sum, smul_dotProduct, sum_dotProduct, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]

private theorem fk_coeff_sq (T : ℕ) :
    (((Real.sqrt (T + 1))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (T + 1))⁻¹ : ℝ) : ℂ) =
      (((T + 1 : ℝ))⁻¹ : ℝ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

/-- **The history state is a unit vector** for a unit witness and well-formed gates. -/
theorem sqNorm_historyState (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1) : sqNorm (historyState x m a gs ψ) = 1 := by
  apply Complex.ofReal_injective
  rw [← star_dotProduct_self_eq_sqNorm, fk_star_historyState_dotProduct]
  conv_lhs => rw [historyState]
  have hterm : ∀ t ∈ Finset.range (gs.length + 1),
      star (tensorProd (applyCircuit (x.length + m + a) (gs.take t) (initState x m a ψ))
        (clockState gs.length t)) ⬝ᵥ
        ((((Real.sqrt (gs.length + 1))⁻¹ : ℝ) : ℂ) •
          ∑ t' ∈ Finset.range (gs.length + 1),
            tensorProd (applyCircuit (x.length + m + a) (gs.take t') (initState x m a ψ))
              (clockState gs.length t')) = (((Real.sqrt (gs.length + 1))⁻¹ : ℝ) : ℂ) := by
    intro t ht
    rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    rw [Finset.sum_eq_single t]
    · rw [tensorProd_star_dotProduct, clockState_dotProduct (by simp at ht; omega),
        ite_eq_left rfl,
        mul_one, star_dotProduct_self_eq_sqNorm,
        sqNorm_applyCircuit (fun g hg => hgs g (List.mem_of_mem_take hg)), sqNorm_initState, hψ,
        Complex.ofReal_one, mul_one]
    · intro t' ht' hne
      rw [tensorProd_star_dotProduct, clockState_dotProduct (by simp at ht'; omega),
        ite_eq_right (Ne.symm hne), mul_zero]
    · intro h
      exact absurd ht h
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, mul_comm _ (((gs.length + 1 : ℕ) : ℂ)), mul_assoc, fk_coeff_sq]
  push_cast
  field_simp

/-- **The history state satisfies the input constraints:** the input Hamiltonian annihilates
it. -/
theorem inputHamiltonian_mulVec_historyState (ψ : Fin (2 ^ m) → ℂ) :
    inputHamiltonian x m a gs.length *ᵥ historyState x m a gs ψ = 0 := by
  have hzero : ∀ (q : ℕ) (b : Bool), q < x.length + m + a →
      embedLocal (x.length + m + a) ![q]
        (localOuter ![if b then 0 else 1] ![if b then 0 else 1]) *ᵥ initState x m a ψ = 0 →
      inputTerm (x.length + m + a) gs.length q b *ᵥ historyState x m a gs ψ = 0 := by
    intro q b hq h0
    rw [historyState, Matrix.mulVec_smul, Matrix.mulVec_sum, Finset.sum_eq_zero, smul_zero]
    intro t ht
    rw [inputTerm_mulVec_tensorProd_clockState hq (by simp at ht; omega)]
    by_cases ht0 : t = 0
    · subst ht0
      rw [List.take_zero]
      exact (congrArg (tensorProd · _) h0).trans (fk_tensorProd_zero_left _)
    · rw [ite_eq_right ht0, tensorProd_zero_right]
  have hproj : ∀ (q : ℕ) (p : ZMod 2),
      (∀ u : Fin (2 ^ (x.length + m + a)), ((qBit q u.val).val : ZMod 2) = p →
        initState x m a ψ u = 0) →
      embedLocal (x.length + m + a) ![q] (localOuter ![p] ![p]) *ᵥ initState x m a ψ = 0 := by
    intro q p h
    rw [localOuter_self_eq_diagonal, embedLocal_diagonal]
    funext u
    rw [Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hu : localBits ![q] u.val = ![p]
    · rw [h u (by simpa [localBits] using congrFun hu 0), mul_zero]
    · rw [ite_eq_right hu, zero_mul]
  rw [inputHamiltonian, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
  rw [Finset.sum_eq_zero fun q _ => hzero _ _ (by omega) (hproj _ _ fun u hu =>
      initState_eq_zero_of_qBit_ne_input ψ u q.isLt fun h => by
        rw [h] at hu
        simp only [Fin.getElem_fin] at hu
        split_ifs at hu <;> exact absurd hu (by decide)),
    Finset.sum_eq_zero fun j hj => hzero _ _ (by simp at hj; omega) (hproj _ _ fun u hu =>
      initState_eq_zero_of_qBit_ne_ancilla ψ u fun h => by
        rw [h] at hu
        exact absurd hu (by decide)),
    add_zero]

/-- **The history state has a legal clock:** the clock Hamiltonian annihilates it. -/
theorem clockHamiltonian_mulVec_historyState (ψ : Fin (2 ^ m) → ℂ) :
    clockHamiltonian (x.length + m + a) gs.length *ᵥ historyState x m a gs ψ = 0 := by
  rw [clockHamiltonian, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [historyState, Matrix.mulVec_smul, Matrix.mulVec_sum, Finset.sum_eq_zero, smul_zero]
  intro t ht
  exact clockTerm_mulVec_tensorProd_clockState (by simp at ht; omega) _

/-- **The history state propagates correctly:** for well-formed gates, the propagation
Hamiltonian annihilates it. -/
theorem propHamiltonian_mulVec_historyState (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (ψ : Fin (2 ^ m) → ℂ) :
    propHamiltonian (x.length + m + a) gs *ᵥ historyState x m a gs ψ = 0 := by
  rw [propHamiltonian, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hg := hgs _ (List.getElem_mem i.isLt)
  have hi := i.isLt
  rw [historyState, Matrix.mulVec_smul, Matrix.mulVec_sum]
  rw [Finset.sum_congr rfl fun t ht => propTerm_mulVec_tensorProd_clockState (t := i.val + 1)
    (g := gs[i]) hg (by omega) hi (by simp at ht; omega) _]
  simp only [Nat.add_sub_cancel]
  have hsplit : ∀ t ∈ Finset.range (gs.length + 1),
      (if t = i.val + 1 then
        (1 / 2 : ℂ) • (tensorProd (applyCircuit (x.length + m + a) (gs.take t)
            (initState x m a ψ)) (clockState gs.length (i.val + 1)) -
          tensorProd ((gateMatrix (x.length + m + a) gs[i])ᴴ *ᵥ
            applyCircuit (x.length + m + a) (gs.take t) (initState x m a ψ))
            (clockState gs.length i.val))
      else if t = i.val then
        (1 / 2 : ℂ) • (tensorProd (applyCircuit (x.length + m + a) (gs.take t)
            (initState x m a ψ)) (clockState gs.length i.val) -
          tensorProd (gateMatrix (x.length + m + a) gs[i] *ᵥ
            applyCircuit (x.length + m + a) (gs.take t) (initState x m a ψ))
            (clockState gs.length (i.val + 1)))
      else 0) =
      (if t = i.val + 1 then
        (1 / 2 : ℂ) • (tensorProd (applyCircuit (x.length + m + a) (gs.take t)
            (initState x m a ψ)) (clockState gs.length (i.val + 1)) -
          tensorProd ((gateMatrix (x.length + m + a) gs[i])ᴴ *ᵥ
            applyCircuit (x.length + m + a) (gs.take t) (initState x m a ψ))
            (clockState gs.length i.val))
      else 0) +
      (if t = i.val then
        (1 / 2 : ℂ) • (tensorProd (applyCircuit (x.length + m + a) (gs.take t)
            (initState x m a ψ)) (clockState gs.length i.val) -
          tensorProd (gateMatrix (x.length + m + a) gs[i] *ᵥ
            applyCircuit (x.length + m + a) (gs.take t) (initState x m a ψ))
            (clockState gs.length (i.val + 1)))
      else 0) := by
    intro t _
    by_cases h1 : t = i.val + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
    ite_eq_left (Finset.mem_range.mpr (by omega)), fk_prefix_succ hgs ψ i,
    fk_gate_adj (g := gs[i]) hg,
    ← smul_add]
  convert smul_zero ((((Real.sqrt (gs.length + 1))⁻¹ : ℝ) : ℂ))
  convert smul_zero (1 / 2 : ℂ)
  abel

/-- **Output energy of the history state.** For well-formed gates, a nonempty gate list and a unit
witness, $\langle \eta | H_{\mathrm{out}} | \eta \rangle = (1 - p) / (T + 1)$, where $p$ is the
acceptance probability of the verifier on the witness. -/
theorem historyState_outputHamiltonian_energy (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (hT : 1 ≤ gs.length) {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1) :
    star (historyState x m a gs ψ) ⬝ᵥ
        (outputHamiltonian (x.length + m + a) gs.length *ᵥ historyState x m a gs ψ) =
      (((1 - acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ))) /
        (gs.length + 1) : ℝ) : ℂ) := by
  have hN : 1 ≤ x.length + m + a := by
    have := (hgs _ (List.getElem_mem (show 0 < gs.length by omega))).2.1
    omega
  have hout : outputHamiltonian (x.length + m + a) gs.length *ᵥ historyState x m a gs ψ =
      (((Real.sqrt (gs.length + 1))⁻¹ : ℝ) : ℂ) •
        tensorProd ((1 - acceptProjector (x.length + m + a)) *ᵥ
          applyCircuit (x.length + m + a) gs (initState x m a ψ)) (clockState gs.length gs.length)
      := by
    rw [outputHamiltonian, historyState, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    rw [Finset.sum_congr rfl fun t ht => outputTerm_mulVec_tensorProd_clockState hN hT
      (by simp at ht; omega) _]
    rw [Finset.sum_eq_single gs.length]
    · rw [ite_eq_left rfl, List.take_length]
    · intro t _ ht
      rw [ite_eq_right ht, tensorProd_zero_right]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  rw [hout, dotProduct_smul, smul_eq_mul, fk_star_historyState_dotProduct]
  rw [Finset.sum_eq_single gs.length]
  · rw [tensorProd_star_dotProduct, clockState_dotProduct le_rfl, ite_eq_left rfl, mul_one,
      List.take_length, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      star_dotProduct_self_eq_sqNorm, fk_star_dotProduct_acceptProjector,
      sqNorm_applyCircuit hgs, sqNorm_initState, hψ, ← mul_assoc, fk_coeff_sq]
    push_cast
    field_simp
  · intro t ht hne
    rw [tensorProd_star_dotProduct, clockState_dotProduct le_rfl, ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- **Completeness of the Feynman–Kitaev construction.** For a verifier with a nonempty list of
gates well-formed on $N = |x| + m + a$ qubits and a unit witness $\psi$, the history state $\eta$
is a unit vector with $\langle \eta | H_{\mathrm{in}} | \eta \rangle =
\langle \eta | H_{\mathrm{clock}} | \eta \rangle = \langle \eta | H_{\mathrm{prop}} | \eta \rangle
= 0$ and $\langle \eta | H_{\mathrm{out}} | \eta \rangle = (1 - p) / (T + 1)$, where $T$ is the
number of gates and $p$ the acceptance probability of the verifier on $\psi$.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4. -/
theorem historyState_energies (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (hT : 1 ≤ gs.length) {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1) :
    sqNorm (historyState x m a gs ψ) = 1 ∧
      star (historyState x m a gs ψ) ⬝ᵥ
        (inputHamiltonian x m a gs.length *ᵥ historyState x m a gs ψ) = 0 ∧
      star (historyState x m a gs ψ) ⬝ᵥ
        (clockHamiltonian (x.length + m + a) gs.length *ᵥ historyState x m a gs ψ) = 0 ∧
      star (historyState x m a gs ψ) ⬝ᵥ
        (propHamiltonian (x.length + m + a) gs *ᵥ historyState x m a gs ψ) = 0 ∧
      star (historyState x m a gs ψ) ⬝ᵥ
          (outputHamiltonian (x.length + m + a) gs.length *ᵥ historyState x m a gs ψ) =
        (((1 - acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ))) /
          (gs.length + 1) : ℝ) : ℂ) :=
  ⟨sqNorm_historyState hgs hψ, by rw [inputHamiltonian_mulVec_historyState, dotProduct_zero],
    by rw [clockHamiltonian_mulVec_historyState, dotProduct_zero],
    by rw [propHamiltonian_mulVec_historyState hgs, dotProduct_zero],
    historyState_outputHamiltonian_energy hgs hT hψ⟩

/-- **Energy of the history state under the weighted Hamiltonian.** Under the hypotheses of
completeness, $\langle \eta | H | \eta \rangle = J_{\mathrm{out}} (1 - p) / (T + 1)$ for the
weighted Feynman–Kitaev Hamiltonian $H$ with any real weights. -/
theorem historyState_fkHamiltonianWeighted_energy
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length)
    {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1) (Jin Jout Jclock Jprop : ℝ) :
    star (historyState x m a gs ψ) ⬝ᵥ
        (fkHamiltonianWeighted x m a gs Jin Jout Jclock Jprop *ᵥ historyState x m a gs ψ) =
      ((Jout * (1 - acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ))) /
        (gs.length + 1) : ℝ) : ℂ) := by
  rw [fkHamiltonianWeighted, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    inputHamiltonian_mulVec_historyState, clockHamiltonian_mulVec_historyState,
    propHamiltonian_mulVec_historyState hgs,
    smul_zero, smul_zero, smul_zero, zero_add, add_zero, add_zero, dotProduct_smul,
    historyState_outputHamiltonian_energy hgs hT hψ, smul_eq_mul]
  push_cast
  ring

/-- **Energy of the history state.** Under the hypotheses of completeness,
$\langle \eta | H | \eta \rangle = (1 - p) / (T + 1)$ for the Feynman–Kitaev Hamiltonian $H$,
where $T$ is the number of gates and $p$ the acceptance probability of the verifier on the
witness.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4. -/
theorem historyState_fkHamiltonian_energy
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length)
    {ψ : Fin (2 ^ m) → ℂ} (hψ : sqNorm ψ = 1) :
    star (historyState x m a gs ψ) ⬝ᵥ (fkHamiltonian x m a gs *ᵥ historyState x m a gs ψ) =
      (((1 - acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ))) /
        (gs.length + 1) : ℝ) : ℂ) := by
  rw [← fkHamiltonianWeighted_one, historyState_fkHamiltonianWeighted_energy hgs hT hψ, one_mul]

end History

end Cslib.Complexity.Classes.QMA.FeynmanKitaev
