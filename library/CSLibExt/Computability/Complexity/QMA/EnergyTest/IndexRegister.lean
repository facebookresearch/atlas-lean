/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.BranchSum
public import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction
public import CSLibExt.Computability.Complexity.QuantumGates.GateAction

/-!
# A kept index register above a work register

States on `m + t` qubits whose high `t` qubits form an index register: the basis index
`r * 2 ^ m + w` splits into an index part `r` and a work part `w`. Three transfer facts move a
circuit through a branch state `∑ r, α r • (ψ r ⊗ |r⟩)`:

* a circuit acting on the work qubits only acts on every branch separately;
* a basis permutation that keeps the index part and acts on the work part through a map
  depending on `r` acts on every branch by that map;
* the phase-shifted Hadamard `e^{iπ/4} H` on every index qubit of `ψ ⊗ |0⟩` prepares the branch
  state with constant amplitude `((1 + i) / 2) ^ t`, of squared modulus `2 ^ {-t}`.

Source: M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
University Press, 2000, Chapter 4 (controlled operations and measurement).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

/-! ## Split basis indices -/

/-- **Split index bound.** The split index is a basis index on $m + t$ qubits. -/
theorem joinIdx_lt {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) :
    r.val * 2 ^ m + w.val < 2 ^ (m + t) := by
  have hr : r.val < 2 ^ t := r.isLt
  have hw : w.val < 2 ^ m := w.isLt
  calc r.val * 2 ^ m + w.val < (r.val + 1) * 2 ^ m := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hw _
    _ ≤ 2 ^ t * 2 ^ m := Nat.mul_le_mul_right _ hr
    _ = 2 ^ (m + t) := by rw [pow_add, Nat.mul_comm]

/-- **Split basis index.** The basis index on $m + t$ qubits with index part $r$ (the high $t$
qubits) and work part $w$ (the low $m$ qubits). -/
def joinIdx {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) : Fin (2 ^ (m + t)) :=
  ⟨r.val * 2 ^ m + w.val, joinIdx_lt r w⟩

/-- **Every index splits.** Every basis index has an index part and a work part. -/
theorem exists_joinIdx {m t : ℕ} (s : Fin (2 ^ (m + t))) :
    ∃ r : Fin (2 ^ t), ∃ w : Fin (2 ^ m), s = joinIdx r w := by
  have hpos : 0 < 2 ^ m := by positivity
  have hdiv : s.val / 2 ^ m < 2 ^ t := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    calc s.val < 2 ^ (m + t) := s.isLt
      _ = 2 ^ t * 2 ^ m := by rw [pow_add, Nat.mul_comm]
  refine ⟨⟨s.val / 2 ^ m, hdiv⟩, ⟨s.val % 2 ^ m, Nat.mod_lt _ hpos⟩, ?_⟩
  apply Fin.ext
  exact (Nat.div_add_mod' s.val (2 ^ m)).symm

/-- **Index part.** Dividing a split index by $2^m$ gives its index part. -/
theorem div_joinIdx {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) :
    (r.val * 2 ^ m + w.val) / 2 ^ m = r.val := by
  rw [Nat.mul_comm r.val, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt w.isLt, Nat.zero_add]

/-- **Work part.** A split index modulo $2^m$ is its work part. -/
theorem mod_joinIdx {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) :
    (r.val * 2 ^ m + w.val) % 2 ^ m = w.val :=
  Nat.mul_add_mod_of_lt w.isLt

/-- **Unique split.** The index and work parts of a split index are determined by it. -/
theorem joinIdx_injective {m t : ℕ} {r r' : Fin (2 ^ t)} {w w' : Fin (2 ^ m)}
    (h : joinIdx r w = joinIdx r' w') : r = r' ∧ w = w' := by
  have hv : r.val * 2 ^ m + w.val = r'.val * 2 ^ m + w'.val := congrArg Fin.val h
  constructor
  · apply Fin.ext
    rw [← div_joinIdx r w, ← div_joinIdx r' w', hv]
  · apply Fin.ext
    have h1 : (r.val * 2 ^ m + w.val) % 2 ^ m = w.val := Nat.mul_add_mod_of_lt w.isLt
    have h2 : (r'.val * 2 ^ m + w'.val) % 2 ^ m = w'.val := Nat.mul_add_mod_of_lt w'.isLt
    rw [← h1, ← h2, hv]

/-- **Sum over a split register.** A sum over the basis of $m + t$ qubits is the double sum over
the index part and the work part. -/
theorem sum_joinIdx {m t : ℕ} {β : Type*} [AddCommMonoid β] (F : Fin (2 ^ (m + t)) → β) :
    ∑ s, F s = ∑ r : Fin (2 ^ t), ∑ w : Fin (2 ^ m), F (joinIdx r w) := by
  have hbij : Function.Bijective (fun p : Fin (2 ^ t) × Fin (2 ^ m) => joinIdx p.1 p.2) := by
    constructor
    · intro p q h
      obtain ⟨h1, h2⟩ := joinIdx_injective h
      exact Prod.ext h1 h2
    · intro s
      obtain ⟨r, w, rfl⟩ := exists_joinIdx s
      exact ⟨(r, w), rfl⟩
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm

/-- **Branch-state amplitudes.** The amplitude of a branch state at a split index is the branch
amplitude times the branch's work amplitude. -/
theorem branchState_joinIdx {m t : ℕ} (α : Fin (2 ^ t) → ℂ)
    (ψ : Fin (2 ^ t) → (Fin (2 ^ m) → ℂ)) (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) :
    branchState α ψ (joinIdx r w) = α r * ψ r w :=
  branchState_apply α ψ r w

/-- **Tensor-product amplitudes.** The amplitude of a tensor product at a split index is the product
of the work and index amplitudes. -/
theorem tensorProd_joinIdx {m t : ℕ} (φ : Fin (2 ^ m) → ℂ) (χ : Fin (2 ^ t) → ℂ)
    (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) :
    tensorProd φ χ (joinIdx r w) = φ w * χ r := by
  unfold tensorProd
  congr 1
  · congr 1
    apply Fin.ext
    change (r.val * 2 ^ m + w.val) % 2 ^ m = w.val
    exact Nat.mul_add_mod_of_lt w.isLt
  · congr 1
    apply Fin.ext
    exact div_joinIdx r w

/-- **Work qubits.** A work qubit of a split index reads the work part. -/
theorem qBit_joinIdx_low {m t k : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) (hk : k < m) :
    qBit k (joinIdx r w).val = qBit k w.val := by
  apply Fin.ext
  change (r.val * 2 ^ m + w.val) / 2 ^ k % 2 = w.val / 2 ^ k % 2
  obtain ⟨d, rfl⟩ : ∃ d, m = k + 1 + d := ⟨m - k - 1, by omega⟩
  have h : r.val * 2 ^ (k + 1 + d) + w.val = w.val + 2 ^ k * (2 * (r.val * 2 ^ d)) := by
    ring
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

/-- **Index qubits.** Index qubit $m + k$ of a split index reads bit $k$ of the index part. -/
theorem qBit_joinIdx_high {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) (k : ℕ) :
    qBit (m + k) (joinIdx r w).val = qBit k r.val := by
  apply Fin.ext
  change (r.val * 2 ^ m + w.val) / 2 ^ (m + k) % 2 = r.val / 2 ^ k % 2
  rw [pow_add, ← Nat.div_div_eq_div_mul, div_joinIdx r w]

/-- **Bit of a split index.** The bit at qubit $q$ of the split index with index part $r$ and work
part $w$: bit $q$ of $w$ for $q < m$, bit $q - m$ of $r$ otherwise. -/
def splitBit {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) (q : ℕ) : Fin 2 :=
  if q < m then qBit q w.val else qBit (q - m) r.val

/-- **Qubits of a split index.** Every qubit of a split index reads the corresponding bit of the
index or work part. -/
theorem qBit_joinIdx {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) (q : ℕ) :
    qBit q (joinIdx r w).val = splitBit r w q := by
  unfold splitBit
  split_ifs with h
  · exact qBit_joinIdx_low r w h
  · obtain ⟨d, rfl⟩ : ∃ d, q = m + d := ⟨q - m, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact qBit_joinIdx_high r w d

/-- **Work-qubit flips.** A flip of a work qubit acts on the work part. -/
theorem flipBit_joinIdx {m t f : ℕ} (hf : f < m) (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) :
    flipBit (m + t) f (joinIdx r w) = joinIdx r (flipBit m f w) := by
  apply fin_eq_of_qBit_eq
  intro k _
  by_cases hkf : k = f
  · subst hkf
    rw [qBit_flipBit_self (by omega), qBit_joinIdx_low r _ hf, qBit_joinIdx_low r _ hf,
      qBit_flipBit_self hf]
  · rw [qBit_flipBit_of_ne hkf, qBit_joinIdx, qBit_joinIdx]
    unfold splitBit
    split_ifs
    · exact (qBit_flipBit_of_ne hkf w).symm
    · rfl

/-! ## Linearity -/

private theorem applyGate_smul (N : ℕ) (g : QGate) (c : ℂ) (ψ : Fin (2 ^ N) → ℂ) :
    applyGate N g (c • ψ) = c • applyGate N g ψ := by
  funext s
  simp only [applyGate, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

private theorem applyCircuit_smul (N : ℕ) (gs : List QGate) (c : ℂ) (ψ : Fin (2 ^ N) → ℂ) :
    applyCircuit N gs (c • ψ) = c • applyCircuit N gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change applyCircuit N gs (applyGate N g (c • ψ)) = c • applyCircuit N gs (applyGate N g ψ)
    rw [applyGate_smul, ih]

/-! ## Work-register circuits -/

private theorem relabelGate_id {g : QGate} (h : g.1 < g.2.1) : relabelGate id g = g := by
  unfold relabelGate
  rw [ite_eq_left (show id g.1 < id g.2.1 from h)]
  rfl

private theorem map_relabelGate_id {N : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) : gs.map (relabelGate id) = gs := by
  have h : ∀ g ∈ gs, relabelGate id g = id g := fun g hg => relabelGate_id (hgs g hg).1
  rw [List.map_congr_left h, List.map_id]

private theorem relabelView_joinIdx {m t : ℕ} (r : Fin (2 ^ t)) (w : Fin (2 ^ m)) :
    relabelView m id (joinIdx r w) = w := by
  apply fin_eq_of_qBit_eq
  intro k hk
  exact (qBit_relabelView m id _ hk).trans (qBit_joinIdx_low r w hk)

private theorem relabelInsert_joinIdx {m t : ℕ} (r : Fin (2 ^ t)) (w s : Fin (2 ^ m)) :
    relabelInsert m id s (joinIdx r w) = joinIdx r s := by
  have hinj : ∀ a b, a < m → b < m → a ≠ b → id a ≠ id b := fun a b _ _ h => h
  have hπ : ∀ a, a < m → id a < m + t := fun a ha => by change a < m + t; omega
  apply fin_eq_of_qBit_eq
  intro p _
  by_cases hpm : p < m
  · exact (qBit_relabelInsert_self hinj hπ s (joinIdx r w) hpm).trans
      (qBit_joinIdx_low r s hpm).symm
  · rw [qBit_relabelInsert_of_forall_ne s (joinIdx r w)
      (fun q hq => by change q ≠ p; omega), qBit_joinIdx, qBit_joinIdx]
    simp only [splitBit, ite_eq_right hpm]

/-- **Work-register circuits act branchwise.** A circuit of gates well-formed on the low $m$
qubits acts on a branch state over a kept index register branch by branch. -/
theorem applyCircuit_branchState_low {m t : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed m g) (α : Fin (2 ^ t) → ℂ)
    (ψ : Fin (2 ^ t) → (Fin (2 ^ m) → ℂ)) :
    applyCircuit (m + t) gs (branchState α ψ) =
      branchState α (fun r => applyCircuit m gs (ψ r)) := by
  funext u
  obtain ⟨r, w, rfl⟩ := exists_joinIdx u
  have hinj : ∀ a b, a < m → b < m → a ≠ b → id a ≠ id b := fun a b _ _ h => h
  have hπ : ∀ a, a < m → id a < m + t := fun a ha => by change a < m + t; omega
  have h := applyCircuit_map_relabelGate hgs hinj hπ (branchState α ψ) (joinIdx r w)
  rw [map_relabelGate_id hgs, relabelView_joinIdx] at h
  rw [h, branchState_joinIdx]
  have hfun : (fun s => branchState α ψ (relabelInsert m id s (joinIdx r w))) = α r • ψ r := by
    funext s
    rw [relabelInsert_joinIdx, branchState_joinIdx]
    rfl
  rw [hfun, applyCircuit_smul]
  rfl

/-- **Index-keeping permutations act branchwise.** Pulling a branch state back along a map that
keeps the index part $r$ and sends the work part $w$ to $\tau(r, w)$ pulls every branch back
along $\tau(r, \cdot)$. -/
theorem branchState_comp {m t : ℕ} (α : Fin (2 ^ t) → ℂ)
    (ψ : Fin (2 ^ t) → (Fin (2 ^ m) → ℂ)) (σ : Fin (2 ^ (m + t)) → Fin (2 ^ (m + t)))
    (τ : Fin (2 ^ t) → Fin (2 ^ m) → Fin (2 ^ m))
    (hσ : ∀ r w, σ (joinIdx r w) = joinIdx r (τ r w)) :
    (fun s => branchState α ψ (σ s)) = branchState α (fun r w => ψ r (τ r w)) := by
  funext s
  obtain ⟨r, w, rfl⟩ := exists_joinIdx s
  simp only [hσ, branchState_joinIdx]

/-- **Clean ancillas.** A branch state whose branches vanish wherever some work qubit of a list
reads $1$ vanishes there too. -/
theorem branchState_eq_zero_of_clean {m t : ℕ} {ws : List ℕ} (hws : ∀ q ∈ ws, q < m)
    (α : Fin (2 ^ t) → ℂ) (ψ : Fin (2 ^ t) → (Fin (2 ^ m) → ℂ))
    (hψ : ∀ r (u : Fin (2 ^ m)), (∃ q ∈ ws, qBit q u.val = 1) → ψ r u = 0)
    (s : Fin (2 ^ (m + t))) (hs : ∃ q ∈ ws, qBit q s.val = 1) : branchState α ψ s = 0 := by
  obtain ⟨r, w, rfl⟩ := exists_joinIdx s
  obtain ⟨q, hq, h1⟩ := hs
  rw [qBit_joinIdx_low r w (hws q hq)] at h1
  rw [branchState_joinIdx, hψ r w ⟨q, hq, h1⟩, mul_zero]

/-! ## Uniform preparation of the index register -/

/-- **Hadamard amplitude.** The amplitude $(1 + i)/2$ of $e^{i\pi/4} H |0\rangle$ on either basis
state. -/
noncomputable def omegaAmp : ℂ := ⟨1 / 2, 1 / 2⟩

/-- **Fair amplitude.** The amplitude $(1 + i)/2$ has squared modulus $1/2$. -/
theorem normSq_omegaAmp : Complex.normSq omegaAmp = 1 / 2 := by
  rw [omegaAmp, Complex.normSq_mk]
  norm_num

private theorem omegaH_col_zero (x : Fin 2) : complexOfGRatMatrix omegaH x 0 = omegaAmp := by
  rw [complexOfGRatMatrix_omegaH]
  fin_cases x <;> rfl

/-- **Hadamard on a clear qubit.** On a state vanishing wherever qubit $q$ reads $1$, the gate
$e^{i\pi/4} H$ at $q$ gives $(1 + i)/2$ times the amplitude of the index with qubit $q$ cleared. -/
theorem applyGate_omegaH_clean {N q p : ℕ} (hqp : q ≠ p) (hq : q < N) (hp : p < N)
    {Ψ : Fin (2 ^ N) → ℂ} (hΨ : ∀ s : Fin (2 ^ N), qBit q s.val = 1 → Ψ s = 0)
    (s : Fin (2 ^ N)) :
    applyGate N (embeddedGate omegaH q p) Ψ s = omegaAmp * Ψ (setQBit N q 0 s) := by
  have hwf := embeddedGate_wellFormed omegaH omegaH_unitary hqp hq hp
  rw [applyGate_embeddedGate hwf, Fin.sum_univ_two, omegaH_col_zero,
    hΨ (setQBit N q 1 s) (qBit_setQBit_self hq 1 s), mul_zero, add_zero]

/-- **Clearing a list of qubits.** The basis index obtained from $s$ by setting the bits at the
listed qubits to $0$. -/
def clearBits (N : ℕ) (qs : List ℕ) (s : Fin (2 ^ N)) : Fin (2 ^ N) :=
  qs.foldr (fun q u => setQBit N q 0 u) s

/-- **Bits of a cleared index.** For $k < N$, bit $k$ of the index obtained from $s$ by clearing
the qubits of a list is $0$ when $k$ is listed and bit $k$ of $s$ otherwise.

Source: derived here. -/
theorem qBit_clearBits {N k : ℕ} {qs : List ℕ} (hk : k < N) (s : Fin (2 ^ N)) :
    qBit k (clearBits N qs s).val = if k ∈ qs then 0 else qBit k s.val := by
  induction qs with
  | nil => simp [clearBits]
  | cons q qs ih =>
    change qBit k (setQBit N q 0 (clearBits N qs s)).val = _
    by_cases hkq : k = q
    · subst hkq
      rw [qBit_setQBit_self hk]
      simp
    · rw [qBit_setQBit_of_ne hkq, ih]
      simp [hkq]

private theorem applyCircuit_omegaH_prep {N p : ℕ} {qs : List ℕ} (hnd : qs.Nodup)
    (hlt : ∀ q ∈ qs, q < N) (hp : p < N) (hpq : p ∉ qs) {Ψ : Fin (2 ^ N) → ℂ}
    (hΨ : ∀ s : Fin (2 ^ N), (∃ q ∈ qs, qBit q s.val = 1) → Ψ s = 0) (s : Fin (2 ^ N)) :
    applyCircuit N (qs.map (fun q => embeddedGate omegaH q p)) Ψ s =
      omegaAmp ^ qs.length * Ψ (clearBits N qs s) := by
  induction qs generalizing Ψ s with
  | nil => simp [applyCircuit, clearBits]
  | cons q qs ih =>
    obtain ⟨hq_nmem, hnd'⟩ := List.nodup_cons.mp hnd
    have hqN : q < N := hlt q List.mem_cons_self
    have hqp : q ≠ p := fun h => hpq (h ▸ List.mem_cons_self)
    have hΦv : ∀ u, applyGate N (embeddedGate omegaH q p) Ψ u =
        omegaAmp * Ψ (setQBit N q 0 u) := fun u =>
      applyGate_omegaH_clean hqp hqN hp (fun s hs => hΨ s ⟨q, List.mem_cons_self, hs⟩) u
    have hΦ0 : ∀ u : Fin (2 ^ N), (∃ q' ∈ qs, qBit q' u.val = 1) →
        applyGate N (embeddedGate omegaH q p) Ψ u = 0 := by
      rintro u ⟨q', hq', h1⟩
      rw [hΦv]
      have hq'q : q' ≠ q := fun h => hq_nmem (h ▸ hq')
      rw [hΨ _ ⟨q', List.mem_cons_of_mem q hq', by rw [qBit_setQBit_of_ne hq'q]; exact h1⟩,
        mul_zero]
    have key : applyCircuit N ((q :: qs).map (fun q => embeddedGate omegaH q p)) Ψ s =
        applyCircuit N (qs.map (fun q => embeddedGate omegaH q p))
          (applyGate N (embeddedGate omegaH q p) Ψ) s := rfl
    rw [key, ih hnd' (fun q' hq' => hlt q' (List.mem_cons_of_mem q hq'))
      (fun h => hpq (List.mem_cons_of_mem q h)) hΦ0, hΦv]
    simp only [List.length_cons, pow_succ, clearBits, List.foldr_cons]
    ring

private theorem qBit_zero_right (k : ℕ) : qBit k 0 = 0 := Fin.ext (by simp [qBit])

/-- **Preparation layer.** The gate $e^{i\pi/4} H$ on each index qubit $m + k$, $k < t$, with a work
qubit as spectator. -/
def prepGates (m t p : ℕ) : List QGate :=
  (List.range t).map (fun k => embeddedGate omegaH (m + k) p)

/-- **Well-formed preparation.** Every gate of the preparation layer is well-formed. -/
theorem prepGates_wellFormed {m t p : ℕ} (hp : p < m) :
    ∀ g ∈ prepGates m t p, QGateWellFormed (m + t) g := by
  intro g hg
  simp only [prepGates, List.mem_map, List.mem_range] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  exact embeddedGate_wellFormed omegaH omegaH_unitary (by omega) (by omega) (by omega)

/-- **Size of the preparation.** The preparation layer has $t$ gates. -/
theorem prepGates_length (m t p : ℕ) : (prepGates m t p).length = t := by
  simp [prepGates]

/-- **Uniform index preparation.** On $\psi \otimes |0\rangle$, the preparation layer gives the
branch state with every branch equal to $\psi$ and constant amplitude $((1 + i) / 2)^t$. -/
theorem applyCircuit_prepGates {m t p : ℕ} (hp : p < m) (ψ : Fin (2 ^ m) → ℂ) :
    applyCircuit (m + t) (prepGates m t p) (tensorProd ψ (zeroState t)) =
      branchState (fun _ => omegaAmp ^ t) (fun _ => ψ) := by
  have hmap : prepGates m t p =
      ((List.range t).map (m + ·)).map (fun q => embeddedGate omegaH q p) := by
    simp only [prepGates, List.map_map]
    rfl
  have hnd : ((List.range t).map (m + ·)).Nodup :=
    List.Nodup.map (fun a b h => Nat.add_left_cancel h) List.nodup_range
  have hlt : ∀ q ∈ (List.range t).map (m + ·), q < m + t := by
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    omega
  have hpq : p ∉ (List.range t).map (m + ·) := by
    intro hq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨k, _, hk⟩ := hq
    omega
  have hΨ : ∀ s : Fin (2 ^ (m + t)), (∃ q ∈ (List.range t).map (m + ·), qBit q s.val = 1) →
      tensorProd ψ (zeroState t) s = 0 := by
    rintro s ⟨q, hq, h1⟩
    obtain ⟨r', w', rfl⟩ := exists_joinIdx s
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨k, _, rfl⟩ := hq
    rw [qBit_joinIdx_high] at h1
    rw [tensorProd_joinIdx]
    have hr0 : r'.val ≠ 0 := by
      intro h0
      rw [h0, qBit_zero_right] at h1
      exact absurd h1 (by decide)
    simp [zeroState, hr0]
  funext u
  obtain ⟨r, w, rfl⟩ := exists_joinIdx u
  rw [hmap, applyCircuit_omegaH_prep hnd hlt (by omega) hpq hΨ, List.length_map,
    List.length_range]
  have hclear : clearBits (m + t) ((List.range t).map (m + ·)) (joinIdx r w) =
      joinIdx (⟨0, by positivity⟩ : Fin (2 ^ t)) w := by
    apply fin_eq_of_qBit_eq
    intro k hk
    rw [qBit_clearBits hk, qBit_joinIdx, qBit_joinIdx]
    unfold splitBit
    by_cases hkm : k < m
    · have hnot : k ∉ (List.range t).map (m + ·) := by
        intro hq
        simp only [List.mem_map, List.mem_range] at hq
        obtain ⟨j, _, hj⟩ := hq
        omega
      rw [ite_eq_right hnot, ite_eq_left hkm, ite_eq_left hkm]
    · have hin : k ∈ (List.range t).map (m + ·) := by
        simp only [List.mem_map, List.mem_range]
        exact ⟨k - m, by omega, by omega⟩
      rw [ite_eq_left hin, ite_eq_right hkm]
      exact (qBit_zero_right _).symm
  rw [hclear, tensorProd_joinIdx, branchState_joinIdx]
  simp [zeroState]

end Cslib.Complexity.Classes.QMA.EnergyTest
