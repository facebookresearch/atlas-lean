/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.CircuitMatrix
public import MathlibExt.LinearAlgebra.Matrix.PartialTrace

/-!
# Circuit depth of a quantum state and trivial families of states

A state `ρ` on `n` qubits is prepared in depth `d` when, for some number `a` of ancilla
qubits, at most `d` layers of arbitrary two-qubit unitary gates on `n + a` qubits map the
all-zero state to a vector whose reduced state on the `n` low-order qubits is `ρ`, that is,
`ρ = Tr_anc (U |0⟩⟨0| U†)`. No geometric locality is assumed. The circuit depth of `ρ` is the
least such `d`, and a family of states, one on `n` qubits for each `n`, is trivial when one
constant bounds the circuit depths of all its members.

## Main definitions

* `TwoQubitGate N`: an arbitrary unitary on two qubits `i < j < N`.
* `TwoQubitGate.apply`: its action on state vectors of `N` qubits.
* `IsLayer`: gates acting on pairwise disjoint pairs of qubits.
* `applyLayers`: the action of a list of layers, first layer first.
* `reducedState`: the reduced state on the low-order qubits.
* `IsPreparedInDepth`, `stateCircuitDepth`, `IsTrivialStateFamily`.

## Main results

* `stateCircuitDepth_le`: a state prepared in depth `d` has circuit depth at most `d`.
* `isPreparedInDepth_stateCircuitDepth`: the circuit depth is attained.
* `isPreparedInDepth_zero_iff` and `reducedState_zeroState_apply`: depth zero prepares
  exactly `|0⋯0⟩⟨0⋯0|`.
* `isTrivialStateFamily_iff`: a family is trivial if and only if one depth prepares all its
  members.

Sources: Anurag Anshu, Nikolas P. Breuckmann, Chinmay Nirkhe, "NLTS Hamiltonians from good
quantum codes", STOC (2023); arXiv:2206.13228. Michael H. Freedman, Matthew B. Hastings,
"Quantum systems on non-k-hyperfinite complexes: a generalization of classical statistical
mechanics on expander graphs", Quantum Information and Computation 14 (2014);
arXiv:1301.1363.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

open MathlibExt.LinearAlgebra.Matrix.PartialTrace

/-- **Two-qubit gate.** A two-qubit gate on `N` qubits acts on two qubits `i < j < N` by an
arbitrary unitary `4 × 4` complex matrix `U`, whose rows and columns are indexed by pairs of
bits, the bit of qubit `i` first. -/
structure TwoQubitGate (N : ℕ) where
  /-- The first qubit the gate acts on. -/
  i : ℕ
  /-- The second qubit the gate acts on. -/
  j : ℕ
  /-- The first qubit precedes the second. -/
  i_lt_j : i < j
  /-- The second qubit is one of the `N` qubits. -/
  j_lt : j < N
  /-- The unitary matrix of the gate. -/
  U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ

/-- **Applying a two-qubit gate.** For a two-qubit gate with unitary `U` on qubits `i` and `j`
and a state vector `ψ` on `N` qubits, the result has value
$\sum_{b \in \{0,1\}^2} U_{(s_i, s_j), b} \, \psi(s[b])$ at a basis index `s`, where `s_k` is bit
`k` of `s` and `s[b]` is `s` with bits `i` and `j` replaced by the two bits of `b`. -/
def TwoQubitGate.apply {N : ℕ} (g : TwoQubitGate N) (ψ : Fin (2 ^ N) → ℂ) :
    Fin (2 ^ N) → ℂ :=
  fun s => ∑ b : Fin 2 × Fin 2,
    (g.U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (qBit g.i s.val, qBit g.j s.val) b *
      ψ (setBits N s.val g.i g.j b)

/-- **Layer of two-qubit gates.** A list of two-qubit gates is a layer when no two of its gates
share a qubit. -/
def IsLayer {N : ℕ} (L : List (TwoQubitGate N)) : Prop :=
  L.Pairwise fun g h => g.i ≠ h.i ∧ g.i ≠ h.j ∧ g.j ≠ h.i ∧ g.j ≠ h.j

/-- **Applying a list of layers.** The layers are applied to a state vector in order, the first
layer first, and the gates of each layer in their list order. -/
def applyLayers {N : ℕ} (C : List (List (TwoQubitGate N))) (ψ : Fin (2 ^ N) → ℂ) :
    Fin (2 ^ N) → ℂ :=
  C.flatten.foldl (fun φ g => g.apply φ) ψ

/-- **Reduced state on the low-order qubits.** For a vector `ψ` on `n + a` qubits, this is the
`2 ^ n × 2 ^ n` matrix obtained from `|ψ⟩⟨ψ|` by tracing out the `a` high-order qubits: its entry
at `(s, t)` is $\sum_{r < 2^a} \psi(s + 2^n r) \, \overline{\psi(t + 2^n r)}$. -/
noncomputable def reducedState (n a : ℕ) (ψ : Fin (2 ^ (n + a)) → ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  partialTraceRight (Matrix.of fun p q => ψ (qubitSplit n a p) * star (ψ (qubitSplit n a q)))

/-- **State prepared in a given depth.** A complex `2 ^ n × 2 ^ n` matrix `ρ` is prepared in
depth `d` when, for some number `a` of ancilla qubits, some list of at most `d` layers of
two-qubit gates on `n + a` qubits maps the all-zero state `|0⟩^{⊗(n+a)}` to a vector whose
reduced state on the `n` low-order qubits, the `a` ancilla qubits traced out, is `ρ`; that is,
`ρ = Tr_anc (U (|0⟩⟨0|^{⊗(n+a)}) U†)` for the product `U` of the gates. The gates are arbitrary
two-qubit unitaries and no geometric locality is assumed. -/
def IsPreparedInDepth (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (d : ℕ) : Prop :=
  ∃ a : ℕ, ∃ C : List (List (TwoQubitGate (n + a))), C.length ≤ d ∧ (∀ L ∈ C, IsLayer L) ∧
    reducedState n a (applyLayers C (zeroState (n + a))) = ρ

/-- **Circuit depth of a quantum state.** The circuit depth of an `n`-qubit state `ρ` is the
least `d` such that `ρ = Tr_anc (U (|0⟩⟨0|^{⊗(n+a)}) U†)` for some number `a` of ancilla qubits
and some circuit `U` of depth `d` made of arbitrary two-qubit gates, with no geometric locality
assumed, as for a state prepared in a given depth. When no such `d` exists, the value is `0`.
Anshu, Breuckmann and Nirkhe, after Freedman and Hastings, define the circuit depth of quantum
states on `n` qubits; the value `0` is a convention beyond them. -/
noncomputable def stateCircuitDepth (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℕ :=
  sInf {d | IsPreparedInDepth n ρ d}

/-- **Trivial family of states.** A family of states `ρ`, with `ρ n` a state on `n` qubits for
every `n`, is trivial when there is a constant `D` such that for every `n` the state `ρ n` has a
circuit depth (some circuit of two-qubit gates prepares it from the all-zero state with
ancillas, as in `IsPreparedInDepth`) and that circuit depth is at most `D`. -/
def IsTrivialStateFamily (ρ : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∃ D : ℕ, ∀ n, (∃ d, IsPreparedInDepth n (ρ n) d) ∧ stateCircuitDepth n (ρ n) ≤ D

theorem IsPreparedInDepth.mono {n : ℕ} {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {d d' : ℕ}
    (h : IsPreparedInDepth n ρ d) (hd : d ≤ d') : IsPreparedInDepth n ρ d' := by
  obtain ⟨a, C, hC, hL, hρ⟩ := h
  exact ⟨a, C, hC.trans hd, hL, hρ⟩

theorem stateCircuitDepth_le {n : ℕ} {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {d : ℕ}
    (h : IsPreparedInDepth n ρ d) : stateCircuitDepth n ρ ≤ d :=
  Nat.sInf_le h

theorem isPreparedInDepth_stateCircuitDepth {n : ℕ}
    {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {d : ℕ} (h : IsPreparedInDepth n ρ d) :
    IsPreparedInDepth n ρ (stateCircuitDepth n ρ) :=
  Nat.sInf_mem (s := {d | IsPreparedInDepth n ρ d}) ⟨d, h⟩

theorem stateCircuitDepth_le_iff {n : ℕ} {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {d : ℕ}
    (h : IsPreparedInDepth n ρ d) (D : ℕ) :
    stateCircuitDepth n ρ ≤ D ↔ IsPreparedInDepth n ρ D :=
  ⟨fun hD => (isPreparedInDepth_stateCircuitDepth h).mono hD, stateCircuitDepth_le⟩

theorem isTrivialStateFamily_iff (ρ : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsTrivialStateFamily ρ ↔ ∃ D : ℕ, ∀ n, IsPreparedInDepth n (ρ n) D := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D, fun n => (isPreparedInDepth_stateCircuitDepth (hD n).1.choose_spec).mono (hD n).2⟩
  · rintro ⟨D, hD⟩
    exact ⟨D, fun n => ⟨⟨D, hD n⟩, stateCircuitDepth_le (hD n)⟩⟩

theorem isPreparedInDepth_zero_iff {n : ℕ} (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsPreparedInDepth n ρ 0 ↔ ∃ a : ℕ, reducedState n a (zeroState (n + a)) = ρ := by
  constructor
  · rintro ⟨a, C, hC, -, hρ⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hC)] at hρ
    exact ⟨a, hρ⟩
  · rintro ⟨a, hρ⟩
    exact ⟨a, [], le_rfl, by simp, hρ⟩

theorem reducedState_zeroState_apply (n a : ℕ) (s t : Fin (2 ^ n)) :
    reducedState n a (zeroState (n + a)) s t = if s.val = 0 ∧ t.val = 0 then 1 else 0 := by
  have hz : ∀ (u : Fin (2 ^ n)) (r : Fin (2 ^ a)),
      zeroState (n + a) (qubitSplit n a (u, r)) = if u.val = 0 ∧ r.val = 0 then 1 else 0 := by
    intro u r
    simp only [zeroState, qubitSplit_apply_val]
    congr 1
    apply propext
    constructor
    · intro h
      have h2 : 2 ^ n * r.val = 0 := by omega
      exact ⟨by omega, (mul_eq_zero.mp h2).resolve_left (by positivity)⟩
    · rintro ⟨hu, hr⟩
      simp [hu, hr]
  simp only [reducedState, partialTraceRight_apply, Matrix.of_apply, hz]
  rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos a⟩ : Fin (2 ^ a))]
  · by_cases hs : s.val = 0 <;> by_cases ht : t.val = 0 <;> simp [hs, ht]
  · intro r _ hr
    have hr' : r.val ≠ 0 := fun h => hr (Fin.ext h)
    simp [hr']
  · simp

end Cslib.Complexity.Classes.QuantumGates
