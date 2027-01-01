/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.Clock
public import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction

/-!
# Padding a verifier to a nonempty gate list

The Feynman–Kitaev construction needs at least one gate. This file pads a verifier circuit
$g_1, \dots, g_T$ on $N = |x| + m + a$ qubits to the circuit $g_1, \dots, g_T, I$ on
$|x| + m + (a + 2)$ qubits, where $I$ is the identity gate on qubits $0$ and $1$ (`padGates`).
The two extra ancilla qubits make the identity gate well formed even when $N < 2$.

* `applyCircuit_tensorProd_zeroState`: a circuit on $N$ qubits, run on $N + j$ qubits, acts on
  $\varphi \otimes |0 \cdots 0\rangle$ as on $\varphi$, the extra qubits staying zero.
* `acceptProb_tensorProd_zeroState`: zero ancillas do not change the acceptance probability.
* `acceptProb_padGates`: the padded circuit accepts every witness with the same probability as
  the original circuit.
* `padded_family`: for a verifier family, the padded family is well formed on the padded
  registers, has exactly one more gate than the original family, and has the same acceptance
  probabilities.

The padded gate list is computed by appending one fixed gate.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; M. A. Nielsen and I. L. Chuang, Quantum Computation and
Quantum Information, Cambridge University Press, 2000, Chapter 4.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open scoped Matrix
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QuantumGates

/-! ## The identity gate -/

/-- **The two-qubit identity matrix** with Gaussian-rational entries. -/
def idGRat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GRat :=
  fun p q => if p = q then gaussRatEnc 1 0 else gaussRatEnc 0 0

/-- **Entries of the identity gate**, in row-major order. -/
def idEntries : List (RatEnc × RatEnc) := entriesOf idGRat

theorem matrixOfEntries_idEntries : matrixOfEntries idEntries = 1 := by
  rw [idEntries, matrixOfEntries_entriesOf]
  ext p q
  simp only [complexOfGRatMatrix, idGRat, Matrix.one_apply]
  split_ifs <;> simp [toComplex_gaussRatEnc, Complex.ext_iff]

/-- **The identity gate** on qubits $0$ and $1$. -/
def idGate : QGate := (0, 1, idEntries)

/-- **The identity gate is well formed** on at least two qubits. -/
theorem qGateWellFormed_idGate {N : ℕ} (hN : 2 ≤ N) : QGateWellFormed N idGate := by
  have hU : star (matrixOfEntries idEntries) * matrixOfEntries idEntries = 1 := by
    rw [matrixOfEntries_idEntries, star_one, one_mul]
  exact ⟨show 0 < 1 by omega, show 1 < N by omega, hU⟩

/-- **The identity gate has the identity gate matrix.** -/
theorem gateMatrix_idGate (N : ℕ) : gateMatrix N idGate = 1 := by
  ext s t
  simp only [gateMatrix, idGate, matrixOfEntries_idEntries, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · rw [ite_eq_right hst]
    split_ifs with h hb
    · exfalso
      apply hst
      apply fin_eq_of_qBit_eq
      intro k hk
      have hb' := Prod.mk.inj hb
      by_cases h0 : k = 0
      · subst h0
        exact hb'.1
      by_cases h1 : k = 1
      · subst h1
        exact hb'.2
      exact h ⟨k, hk⟩ h0 h1
    · rfl
    · rfl

/-- **Applying the identity gate does nothing.** -/
theorem applyGate_idGate {N : ℕ} (hN : 2 ≤ N) (ψ : Fin (2 ^ N) → ℂ) :
    applyGate N idGate ψ = ψ := by
  rw [applyGate_eq_gateMatrix_mulVec (qGateWellFormed_idGate hN), gateMatrix_idGate,
    Matrix.one_mulVec]

/-! ## Padded gate lists -/

/-- **Padded gate list.** The gate list followed by the identity gate on qubits $0$ and $1$. -/
def padGates (gs : List QGate) : List QGate := gs ++ [idGate]

theorem length_padGates (gs : List QGate) : (padGates gs).length = gs.length + 1 := by
  simp [padGates]

theorem one_le_length_padGates (gs : List QGate) : 1 ≤ (padGates gs).length := by
  rw [length_padGates]
  omega

/-- **The padded circuit computes the same state** on at least two qubits. -/
theorem applyCircuit_padGates {N : ℕ} (hN : 2 ≤ N) (gs : List QGate) (ψ : Fin (2 ^ N) → ℂ) :
    applyCircuit N (padGates gs) ψ = applyCircuit N gs ψ := by
  rw [padGates, applyCircuit_append]
  simp only [applyCircuit, List.foldl_cons, List.foldl_nil]
  exact applyGate_idGate hN _

/-- **The padded gates are well formed** on two more qubits. -/
theorem qGateWellFormed_padGates {N : ℕ} {gs : List QGate} (hgs : ∀ g ∈ gs, QGateWellFormed N g) :
    ∀ g ∈ padGates gs, QGateWellFormed (N + 2) g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨h1, h2, h3⟩ := hgs g hg
    exact ⟨h1, by omega, h3⟩
  · rw [List.mem_singleton.mp hg]
    exact qGateWellFormed_idGate (by omega)

/-! ## Extra zero ancillas -/

private theorem relabelGate_id_of_lt {g : QGate} (h : g.1 < g.2.1) : relabelGate id g = g := by
  simp [relabelGate, h]

private theorem map_relabelGate_id {N : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) : gs.map (relabelGate id) = gs := by
  conv_rhs => rw [← List.map_id gs]
  exact List.map_congr_left fun g hg => relabelGate_id_of_lt (hgs g hg).1

private theorem relabelView_id_qubitSplit {N j : ℕ} (p : Fin (2 ^ N)) (q : Fin (2 ^ j)) :
    relabelView N id (qubitSplit N j (p, q)) = p := by
  apply fin_eq_of_qBit_eq
  intro k hk
  rw [qBit_relabelView N id _ hk, qubitSplit_apply_val]
  exact qBit_add_two_pow_mul_low p.val q.val hk

private theorem relabelInsert_id_qubitSplit {N j : ℕ} (s p : Fin (2 ^ N)) (q : Fin (2 ^ j)) :
    relabelInsert N id s (qubitSplit N j (p, q)) = qubitSplit N j (s, q) := by
  apply fin_eq_of_qBit_eq
  intro k hk
  by_cases hkN : k < N
  · have h := qBit_relabelInsert_self (π := id) (N := N + j) (fun a b _ _ h => h)
      (fun a ha => Nat.lt_add_right j ha) s (qubitSplit N j (p, q)) hkN
    refine h.trans ?_
    simp only [qubitSplit_apply_val]
    exact (qBit_add_two_pow_mul_low s.val q.val hkN).symm
  · rw [qBit_relabelInsert_of_forall_ne (π := id) s _ (p := k)
      (fun r hr (h : r = k) => hkN (h ▸ hr))]
    simp only [qubitSplit_apply_val]
    obtain ⟨r, rfl⟩ : ∃ r, k = N + r := ⟨k - N, by omega⟩
    rw [qBit_add_two_pow_mul_high _ _ _ p.isLt, qBit_add_two_pow_mul_high _ _ _ s.isLt]

private theorem applyCircuit_smul {N : ℕ} {gs : List QGate} (hgs : ∀ g ∈ gs, QGateWellFormed N g)
    (c : ℂ) (φ : Fin (2 ^ N) → ℂ) :
    applyCircuit N gs (c • φ) = c • applyCircuit N gs φ := by
  rw [applyCircuit_eq_circuitMatrix_mulVec hgs, applyCircuit_eq_circuitMatrix_mulVec hgs,
    Matrix.mulVec_smul]

/-- **Running a circuit on extra zero qubits.** For gates well formed on $N$ qubits, running the
circuit on $N + j$ qubits maps $\varphi \otimes |0 \cdots 0\rangle$ to
$U \varphi \otimes |0 \cdots 0\rangle$, where $U \varphi$ is the result on $N$ qubits. -/
theorem applyCircuit_tensorProd_zeroState {N j : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) (φ : Fin (2 ^ N) → ℂ) :
    applyCircuit (N + j) gs (tensorProd φ (zeroState j)) =
      tensorProd (applyCircuit N gs φ) (zeroState j) := by
  funext u
  obtain ⟨⟨p, q⟩, rfl⟩ := (qubitSplit N j).surjective u
  have h := applyCircuit_map_relabelGate (N := N + j) (π := id) hgs (fun a b _ _ h => h)
    (fun a ha => Nat.lt_add_right j ha) (tensorProd φ (zeroState j)) (qubitSplit N j (p, q))
  rw [map_relabelGate_id hgs] at h
  rw [h, relabelView_id_qubitSplit, tensorProd_qubitSplit]
  have hfun : (fun s => tensorProd φ (zeroState j) (relabelInsert N id s (qubitSplit N j (p, q))))
      = zeroState j q • φ := by
    funext s
    rw [relabelInsert_id_qubitSplit, tensorProd_qubitSplit, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hfun, applyCircuit_smul hgs, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Zero ancillas do not change the acceptance probability.** For every vector $\psi$ on $N$
qubits, $\psi \otimes |0 \cdots 0\rangle$ on $N + j$ qubits has the acceptance probability of
$\psi$. -/
theorem acceptProb_tensorProd_zeroState {N j : ℕ} (ψ : Fin (2 ^ N) → ℂ) :
    acceptProb (tensorProd ψ (zeroState j)) = acceptProb ψ := by
  unfold acceptProb
  rw [← Equiv.sum_comp (qubitSplit N j), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hz0 : (0 : ℕ) < 2 ^ j := Nat.two_pow_pos j
  rw [Finset.sum_eq_single (⟨0, hz0⟩ : Fin (2 ^ j))]
  · rw [tensorProd_qubitSplit]
    have hv : (qubitSplit N j (p, ⟨0, hz0⟩)).val = p.val := by
      rw [qubitSplit_apply_val]
      simp
    rw [hv]
    simp [zeroState]
  · intro q _ hq
    rw [tensorProd_qubitSplit]
    have hq0 : zeroState j q = 0 := by
      simp only [zeroState]
      exact ite_eq_right fun h => hq (Fin.ext h)
    simp [hq0]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem tensorProd_zeroState_add_two {L a : ℕ} (φ : Fin (2 ^ L) → ℂ) :
    tensorProd φ (zeroState (a + 2)) = tensorProd (tensorProd φ (zeroState a)) (zeroState 2) := by
  funext s
  have hmod : s.val % 2 ^ (L + a) % 2 ^ L = s.val % 2 ^ L :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right L a))
  simp only [tensorProd, zeroState, hmod]
  by_cases h1 : s.val < 2 ^ L
  · have h2 : s.val < 2 ^ (L + a) :=
      lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right L a))
    have h3 : s.val % 2 ^ (L + a) / 2 ^ L = 0 := by
      rw [Nat.mod_eq_of_lt h2]
      exact Nat.div_eq_of_lt h1
    simp [Nat.div_eq_of_lt h1, h3, Nat.div_eq_of_lt h2]
  · have hL : s.val / 2 ^ L ≠ 0 := (Nat.div_pos (not_lt.mp h1) (Nat.two_pow_pos L)).ne'
    rw [ite_eq_right hL, mul_zero]
    by_cases h2 : s.val < 2 ^ (L + a)
    · have h4 : s.val % 2 ^ (L + a) / 2 ^ L ≠ 0 := by
        rw [Nat.mod_eq_of_lt h2]
        exact hL
      simp [h4]
    · have h3 : s.val / 2 ^ (L + a) ≠ 0 := (Nat.div_pos (not_lt.mp h2) (Nat.two_pow_pos _)).ne'
      rw [ite_eq_right h3, mul_zero]

/-- **Two more ancillas in the initial state.** The initial state with $a + 2$ ancillas is the
initial state with $a$ ancillas tensored with $|00\rangle$. -/
theorem initState_add_two (x : List Bool) (m a : ℕ) (ψ : Fin (2 ^ m) → ℂ) :
    initState x m (a + 2) ψ = tensorProd (initState x m a ψ) (zeroState 2) := by
  unfold initState
  exact tensorProd_zeroState_add_two _

/-- **Padding preserves acceptance probabilities.** For gates well formed on
$N = |x| + m + a$ qubits and every witness $\psi$, the padded circuit on $N + 2$ qubits, applied
to the initial state with $a + 2$ ancillas, accepts with the probability with which the original
circuit accepts on $N$ qubits. -/
theorem acceptProb_padGates {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (ψ : Fin (2 ^ m) → ℂ) :
    acceptProb (applyCircuit (x.length + m + a + 2) (padGates gs) (initState x m (a + 2) ψ)) =
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) := by
  rw [applyCircuit_padGates (by omega), initState_add_two, applyCircuit_tensorProd_zeroState hgs,
    acceptProb_tensorProd_zeroState]

/-- **The padded verifier family.** Let a verifier family assign to each input $x$ a witness
length $w(|x|)$, an ancilla count $a(|x|)$ and a gate list well formed on
$N = |x| + w(|x|) + a(|x|)$ qubits. The padded family, with ancilla count $a(|x|) + 2$ and gate
list followed by the identity gate on qubits $0$ and $1$, is well formed on $N + 2$ qubits, has
exactly one more gate (so at least one), and accepts every witness with the same probability. -/
theorem padded_family {wit anc : ℕ → ℕ} {gates : List Bool → List QGate}
    (hwf : ∀ x, ∀ g ∈ gates x, QGateWellFormed (x.length + wit x.length + anc x.length) g) :
    (∀ x, ∀ g ∈ padGates (gates x),
      QGateWellFormed (x.length + wit x.length + (anc x.length + 2)) g) ∧
    (∀ x, (padGates (gates x)).length = (gates x).length + 1) ∧
    (∀ x, 1 ≤ (padGates (gates x)).length) ∧
    (∀ (x : List Bool) (ψ : Fin (2 ^ wit x.length) → ℂ),
      acceptProb (applyCircuit (x.length + wit x.length + (anc x.length + 2)) (padGates (gates x))
          (initState x (wit x.length) (anc x.length + 2) ψ)) =
        acceptProb (applyCircuit (x.length + wit x.length + anc x.length) (gates x)
          (initState x (wit x.length) (anc x.length) ψ))) :=
  ⟨fun x => qGateWellFormed_padGates (hwf x), fun _ => length_padGates _,
    fun _ => one_le_length_padGates _, fun x ψ => acceptProb_padGates (hwf x) ψ⟩

end Cslib.Complexity.Classes.QMA.Hardness
