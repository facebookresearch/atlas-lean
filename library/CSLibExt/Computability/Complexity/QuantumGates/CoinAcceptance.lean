/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction
public import CSLibExt.Computability.Complexity.QuantumGates.ToffoliProgram
public import CSLibExt.Computability.Complexity.QMA.PerLabelMeasurement

/-!
# Fair coins in front of a reversible circuit

The square root of NOT, applied to a wire that reads $0$, gives two amplitudes of squared modulus
$1/2$, and its entries are Gaussian rationals. `coinGates` applies it to a list of wires. On a
basis state whose listed wires read $0$, the result has squared amplitude $2^{-p}$, for $p$ listed
wires, at each index that agrees with the initial one off these wires, and $0$ elsewhere
(`normSq_applyCircuit_coinGates`). If a gate list that permutes the basis states follows, the
probability that a given wire reads $1$ is the fraction of the $2^p$ coin strings for which the
image of the initial index with these coins has that bit equal to $1$
(`acceptProb_coinGates_perm`).

Source: derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

/-- **Coin gates.** The square root of NOT on each wire $q$ of the list, with wire $q + 1$ as the
unused second qubit of the gate. -/
def coinGates (Q : List ℕ) : List QGate := Q.map fun q => embeddedGate vGate q (q + 1)

theorem coinGates_wellFormed {N : ℕ} {Q : List ℕ} (hQ : ∀ q ∈ Q, q + 1 < N) :
    ∀ g ∈ coinGates Q, QGateWellFormed N g := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  have := hQ q hq
  exact embeddedGate_wellFormed vGate vGate_unitary (by omega) (by omega) this

private theorem normSq_vGate_zero (x : Fin 2) :
    Complex.normSq (complexOfGRatMatrix vGate x 0) = 1 / 2 := by
  fin_cases x <;>
    norm_num [complexOfGRatMatrix, vGate, toComplex_gaussRatEnc, Complex.normSq_apply]

-- One coin: `P` marks the wires that already carry a coin.
private theorem normSq_coin {N q : ℕ} (hq : q + 1 < N) (s₀ : Fin (2 ^ N))
    (h0 : qBit q s₀.val = 0) (P : ℕ → Prop) (hP : ¬ P q) (c : ℝ) [DecidablePred P]
    (ψ : Fin (2 ^ N) → ℂ)
    (hψ : ∀ t, Complex.normSq (ψ t) =
      if ∀ k < N, ¬ P k → qBit k t.val = qBit k s₀.val then c else 0) (t : Fin (2 ^ N)) :
    Complex.normSq (applyGate N (embeddedGate vGate q (q + 1)) ψ t) =
      if ∀ k < N, ¬ (P k ∨ k = q) → qBit k t.val = qBit k s₀.val then c * (1 / 2) else 0 := by
  have hqN : q < N := by omega
  have h1 : ψ (setQBit N q 1 t) = 0 := by
    rw [← Complex.normSq_eq_zero, hψ, ite_eq_right]
    intro h
    have := h q hqN hP
    rw [qBit_setQBit_self hqN, h0] at this
    exact one_ne_zero this
  have hiff : (∀ k < N, ¬ P k → qBit k (setQBit N q 0 t).val = qBit k s₀.val) ↔
      ∀ k < N, ¬ (P k ∨ k = q) → qBit k t.val = qBit k s₀.val := by
    constructor
    · intro h k hk hPk
      rw [← h k hk fun h' => hPk (.inl h'), qBit_setQBit_of_ne fun h' => hPk (.inr h')]
    · intro h k hk hPk
      by_cases hkq : k = q
      · rw [hkq, qBit_setQBit_self hqN, h0]
      · rw [qBit_setQBit_of_ne hkq, h k hk (by tauto)]
  rw [applyGate_embeddedGate (embeddedGate_wellFormed vGate vGate_unitary (by omega) hqN hq),
    Fin.sum_univ_two, h1, mul_zero, add_zero, map_mul, normSq_vGate_zero, hψ]
  simp only [hiff]
  split_ifs <;> ring

private theorem normSq_coins {N : ℕ} (s₀ : Fin (2 ^ N)) (Q : List ℕ) :
    ∀ (P : ℕ → Prop) [DecidablePred P] (c : ℝ) (ψ : Fin (2 ^ N) → ℂ), Q.Nodup →
      (∀ q ∈ Q, q + 1 < N ∧ qBit q s₀.val = 0 ∧ ¬ P q) →
      (∀ t, Complex.normSq (ψ t) =
        if ∀ k < N, ¬ P k → qBit k t.val = qBit k s₀.val then c else 0) →
      ∀ t, Complex.normSq (applyCircuit N (coinGates Q) ψ t) =
        if ∀ k < N, ¬ (P k ∨ k ∈ Q) → qBit k t.val = qBit k s₀.val
        then c * (1 / 2) ^ Q.length else 0 := by
  induction Q with
  | nil =>
    intro P _ c ψ _ _ hψ t
    simpa [coinGates, applyCircuit] using hψ t
  | cons q Q ih =>
    intro P _ c ψ hnd hQ hψ t
    obtain ⟨hq, h0, hP⟩ := hQ q List.mem_cons_self
    rw [List.nodup_cons] at hnd
    have h := ih (fun k => P k ∨ k = q) (c * (1 / 2))
      (applyGate N (embeddedGate vGate q (q + 1)) ψ) hnd.2
      (fun r hr => ⟨(hQ r (List.mem_cons_of_mem q hr)).1, (hQ r (List.mem_cons_of_mem q hr)).2.1,
        fun h => h.elim (hQ r (List.mem_cons_of_mem q hr)).2.2
          fun h' => hnd.1 (h' ▸ hr)⟩)
      (normSq_coin hq s₀ h0 P hP c ψ hψ) t
    refine Eq.trans h ?_
    simp only [List.mem_cons, or_assoc, List.length_cons, pow_succ']
    congr 1
    ring

/-- **Squared amplitudes after the coin gates.** Let $s_0$ be a basis index and $Q$ a list of $p$
different wires, each reading $0$ in $s_0$ and followed by another wire. After the coin gates on
$Q$ are applied to the basis state of $s_0$, the squared modulus of the amplitude at $t$ is
$2^{-p}$ when $t$ has the bits of $s_0$ on every wire outside $Q$, and $0$ otherwise.

Source: derived here. -/
theorem normSq_applyCircuit_coinGates {N : ℕ} {Q : List ℕ} (hnd : Q.Nodup)
    (hQ : ∀ q ∈ Q, q + 1 < N) (s₀ : Fin (2 ^ N)) (h0 : ∀ q ∈ Q, qBit q s₀.val = 0)
    (t : Fin (2 ^ N)) :
    Complex.normSq (applyCircuit N (coinGates Q) (Pi.single s₀ 1) t) =
      if ∀ k < N, k ∉ Q → qBit k t.val = qBit k s₀.val then (1 / 2) ^ Q.length else 0 := by
  have h := normSq_coins s₀ Q (fun _ => False) 1 (Pi.single s₀ 1) hnd
    (fun q hq => ⟨hQ q hq, h0 q hq, not_false⟩) (fun t => ?_) t
  · simpa using h
  · by_cases ht : t = s₀
    · subst ht
      simp
    · rw [Pi.single_eq_of_ne ht, map_zero, ite_eq_right]
      exact fun h => ht (fin_eq_of_qBit_eq fun k hk => h k hk not_false)

/-- **Acceptance of a reversible circuit with fair coins.** Let $c + p < N$ and $0 < o < N$, let
$s_0$ be a basis index on $N$ qubits whose wires $c, \dots, c + p - 1$ read $0$, and let $G$ be a
gate list acting as a permutation $\sigma$ of the basis indices. Apply to the basis state of
$s_0$ the coin gates on the wires $c, \dots, c + p - 1$, then $G$, and then the swap of the qubits
$0$ and $o$. The probability that qubit $0$ measures $1$ is the number of $z \in \{0,1\}^p$ for
which bit $o$ of $\sigma(s_0[z])$ is $1$, divided by $2^p$, where $s_0[z]$ is $s_0$ with $z$
written on the wires $c, \dots, c + p - 1$.

Source: derived here. -/
theorem acceptProb_coinGates_perm {N c p o : ℕ} (hc : c + p < N) (ho0 : 0 < o) (ho : o < N)
    {G : List QGate} {σ : Equiv.Perm (Fin (2 ^ N))} (hG : ActsAsPerm N G σ)
    (s₀ : Fin (2 ^ N)) (h0 : ∀ q < p, qBit (c + q) s₀.val = 0) :
    acceptProb (applyCircuit N (coinGates (List.range' c p) ++ (G ++ [QMA.outputSwap o]))
      (Pi.single s₀ 1)) =
      Fintype.card {z : Fin (2 ^ p) //
        qBit o (σ (relabelInsert p (c + ·) z s₀)).val = 1} / 2 ^ p := by
  have hinj : ∀ a b, a < p → b < p → a ≠ b → c + a ≠ c + b := by omega
  have hπ : ∀ a, a < p → c + a < N := by omega
  have hmem : ∀ k, k ∈ List.range' c p ↔ ∃ q < p, c + q = k := fun k => by
    rw [List.mem_range'_1]
    exact ⟨fun h => ⟨k - c, by omega, by omega⟩, by rintro ⟨q, hq, rfl⟩; omega⟩
  have hcoin := normSq_applyCircuit_coinGates (N := N) (Q := List.range' c p)
    List.nodup_range' (fun q hq => by have := (hmem q).mp hq; omega) s₀ (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := (hmem q).mp hq
      exact h0 i hi)
  rw [List.length_range'] at hcoin
  rw [applyCircuit_append, applyCircuit_append, QMA.acceptProb_outputSwap ho0 ho]
  have hw : ∀ φ : Fin (2 ^ N) → ℂ, (∑ s : Fin (2 ^ N),
      if qBit o s.val = 1 then (starRingEnd ℂ (φ s) * φ s).re else 0) =
      ∑ s : Fin (2 ^ N), (if qBit o s.val = 1 then 1 else 0) * Complex.normSq (φ s) := fun φ =>
    Finset.sum_congr rfl fun s _ => by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, ite_mul, one_mul, zero_mul]
  rw [hw, hG.sum_normSq (fun s => if qBit o s.val = 1 then 1 else 0)]
  have hins : Function.Injective fun z : Fin (2 ^ p) => relabelInsert p (c + ·) z s₀ :=
    Function.LeftInverse.injective (g := relabelView p (c + ·)) fun z =>
      relabelView_relabelInsert hinj hπ z s₀
  rw [← Fintype.sum_of_injective _ hins (fun z =>
      (if qBit o (σ (relabelInsert p (c + ·) z s₀)).val = 1 then 1 else 0) * (1 / 2 : ℝ) ^ p)]
  · rw [← Finset.sum_mul, Finset.sum_boole, Fintype.card_subtype, one_div, inv_pow,
      div_eq_mul_inv]
  · intro t ht
    have hne : ¬ ∀ k < N, k ∉ List.range' c p → qBit k t.val = qBit k s₀.val := by
      intro h
      refine ht ⟨relabelView p (c + ·) t, fin_eq_of_qBit_eq fun k hk => ?_⟩
      by_cases hkQ : k ∈ List.range' c p
      · obtain ⟨q, hq, rfl⟩ := (hmem k).mp hkQ
        exact (qBit_relabelInsert_self hinj hπ _ _ hq).trans (qBit_relabelView p (c + ·) t hq)
      · rw [h k hk hkQ]
        exact qBit_relabelInsert_of_forall_ne _ _ fun q hq he => hkQ ((hmem k).mpr ⟨q, hq, he⟩)
    rw [hcoin, ite_eq_right hne, mul_zero]
  · intro z
    have he : ∀ k < N, k ∉ List.range' c p →
        qBit k (relabelInsert p (c + ·) z s₀).val = qBit k s₀.val := fun k _ hkQ =>
      qBit_relabelInsert_of_forall_ne _ _ fun q hq he => hkQ ((hmem k).mpr ⟨q, hq, he⟩)
    rw [hcoin, ite_eq_left he]

end Cslib.Complexity.Classes.QuantumGates
