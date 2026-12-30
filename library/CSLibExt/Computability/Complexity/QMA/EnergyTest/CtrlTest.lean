/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.PerLabelMeasurement
public import CSLibExt.Computability.Complexity.QMA.EnergyTest.IndexRegister

/-!
# The per-label Pauli test controlled by a flag qubit

The controlled core `ctrlCore addr a b neg f anc` is the per-label core of
per-label measurement circuit (basis changes, parity into the answer ancilla `anc`, sign flip) with
every gate controlled by the flag qubit `f`: basis changes become controlled one-qubit gates, a
parity CNOT becomes a five-gate Toffoli, and the sign `X` becomes a CNOT from the flag.

On a state vanishing wherever the flag reads `1` the controlled core is the identity; on the same
state with the flag flipped to `1` it acts as the uncontrolled core, followed by the flag flip.

Source: M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
University Press, 2000, Section 4.3 (controlled operations); A. Barenco et al., *Elementary gates
for quantum computation*, Phys. Rev. A 52 (1995), Lemma 6.1 (the Toffoli list).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

/-- **Flag off.** A state vanishes wherever qubit $f$ reads $1$. -/
def OffOn (N f : ℕ) (φ : Fin (2 ^ N) → ℂ) : Prop :=
  ∀ s : Fin (2 ^ N), qBit f s.val = 1 → φ s = 0

/-- **A bit other than $0$ is $1$.** For $x \in \{0, 1\}$, $x \ne 0$ if and only if $x = 1$. -/
theorem fin2_ne_zero_iff (x : Fin 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x <;> decide

/-- **Flipping a clear qubit.** Flipping a qubit that does not read $1$ makes it read $1$. -/
theorem qBit_flipBit_eq_one {N f : ℕ} (hf : f < N) {s : Fin (2 ^ N)} (h : qBit f s.val ≠ 1) :
    qBit f (flipBit N f s).val = 1 := by
  rw [qBit_flipBit_self hf]
  revert h
  generalize qBit f s.val = x
  fin_cases x <;> decide

/-- **Gates avoiding the flag keep it off.** A circuit of well-formed gates avoiding qubit $f$
keeps a state vanishing where $f$ reads $1$. -/
theorem offOn_applyCircuit {N f : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g ∧ f ≠ g.1 ∧ f ≠ g.2.1) {φ : Fin (2 ^ N) → ℂ}
    (hφ : OffOn N f φ) : OffOn N f (applyCircuit N gs φ) := by
  intro s hs
  exact applyCircuit_eq_zero_of_qBit_ne hgs 0
    (fun u hu => hφ u ((fin2_ne_zero_iff _).mp hu)) s ((fin2_ne_zero_iff _).mpr hs)

/-- **Control relation.** The first gate list is the second one controlled by qubit $f$: idle on
states with the flag at $0$, and the flag-flipped action of the second list on the flag-flipped
state; the gates of the second list are well-formed and avoid $f$. -/
structure CtrlRel (N f : ℕ) (gs' gs : List QGate) : Prop where
  idle : ∀ φ, OffOn N f φ → applyCircuit N gs' φ = φ
  flip : ∀ φ, OffOn N f φ → applyCircuit N gs' (fun s => φ (flipBit N f s)) =
    fun s => applyCircuit N gs φ (flipBit N f s)
  base : ∀ g ∈ gs, QGateWellFormed N g ∧ f ≠ g.1 ∧ f ≠ g.2.1

/-- **Empty lists.** The empty list is the empty list controlled by any flag. -/
theorem ctrlRel_nil (N f : ℕ) : CtrlRel N f [] [] :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by simp⟩

/-- **Concatenation.** The control relation is compatible with concatenation. -/
theorem ctrlRel_append {N f : ℕ} {a' a b' b : List QGate} (h1 : CtrlRel N f a' a)
    (h2 : CtrlRel N f b' b) : CtrlRel N f (a' ++ b') (a ++ b) where
  idle := by
    intro φ hφ
    rw [applyCircuit_append, h1.idle φ hφ, h2.idle φ hφ]
  flip := by
    intro φ hφ
    rw [applyCircuit_append, h1.flip φ hφ, h2.flip _ (offOn_applyCircuit h1.base hφ),
      applyCircuit_append]
  base := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact h1.base g h
    · exact h2.base g h

/-- **Concatenation over a list.** The control relation is compatible with concatenating the gate
lists of the elements of a list. -/
theorem ctrlRel_flatMap {N f : ℕ} {α : Type*} (l : List α) (F' F : α → List QGate)
    (h : ∀ x ∈ l, CtrlRel N f (F' x) (F x)) : CtrlRel N f (l.flatMap F') (l.flatMap F) := by
  induction l with
  | nil => exact ctrlRel_nil N f
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ctrlRel_append (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem embeddedGate_avoid {U : Matrix (Fin 2) (Fin 2) GRat} {f q p : ℕ} (hfq : f ≠ q)
    (hfp : f ≠ p) : f ≠ (embeddedGate U q p).1 ∧ f ≠ (embeddedGate U q p).2.1 := by
  unfold embeddedGate
  split_ifs
  exacts [⟨hfq, hfp⟩, ⟨hfp, hfq⟩]

private theorem controlledGate_avoid {U : Matrix (Fin 2) (Fin 2) GRat} {f c t : ℕ}
    (hfc : f ≠ c) (hft : f ≠ t) :
    f ≠ (controlledGate U c t).1 ∧ f ≠ (controlledGate U c t).2.1 := by
  unfold controlledGate
  split_ifs
  exacts [⟨hfc, hft⟩, ⟨hft, hfc⟩]

/-- **Controlled one-qubit gate.** A controlled one-qubit gate with control $f$ is the embedded
gate controlled by $f$. -/
theorem ctrlRel_controlledGate {N f q p : ℕ} {U : Matrix (Fin 2) (Fin 2) GRat}
    (hU : star (complexOfGRatMatrix U) * complexOfGRatMatrix U = 1)
    (hfq : f ≠ q) (hfp : f ≠ p) (hqp : q ≠ p) (hf : f < N) (hq : q < N) (hp : p < N) :
    CtrlRel N f [controlledGate U f q] [embeddedGate U q p] where
  idle := by
    intro φ hφ
    funext s
    change applyGate N (controlledGate U f q) φ s = φ s
    rw [applyGate_controlledGate (controlledGate_wellFormed U hU hfq hf hq)]
    split_ifs with h
    · rw [hφ s h]
      exact Finset.sum_eq_zero (fun b _ => by
        rw [hφ _ (by rw [qBit_setQBit_of_ne hfq]; exact h), mul_zero])
    · rfl
  flip := by
    intro φ hφ
    funext s
    change applyGate N (controlledGate U f q) (fun s => φ (flipBit N f s)) s =
      applyGate N (embeddedGate U q p) φ (flipBit N f s)
    rw [applyGate_controlledGate (controlledGate_wellFormed U hU hfq hf hq),
      applyGate_embeddedGate (embeddedGate_wellFormed U hU hqp hq hp),
      qBit_flipBit_of_ne (Ne.symm hfq)]
    split_ifs with h
    · exact Finset.sum_congr rfl (fun b _ => by rw [flipBit_setQBit_comm (Ne.symm hfq)])
    · have h1 : qBit f (flipBit N f s).val = 1 := qBit_flipBit_eq_one hf h
      change φ (flipBit N f s) = _
      rw [hφ _ h1]
      exact (Finset.sum_eq_zero (fun b _ => by
        rw [hφ _ (by rw [qBit_setQBit_of_ne hfq]; exact h1), mul_zero])).symm
  base := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨embeddedGate_wellFormed U hU hqp hq hp, embeddedGate_avoid hfq hfp⟩

/-- **Toffoli.** The five-gate Toffoli from $f$ and $q$ into $a$ is the CNOT from $q$ into $a$
controlled by $f$. -/
theorem ctrlRel_toffoli {N f q a : ℕ} (hfq : f ≠ q) (hfa : f ≠ a) (hqa : q ≠ a) (hf : f < N)
    (hq : q < N) (ha : a < N) : CtrlRel N f (toffoliGates f q a) [controlledGate xGate q a] where
  idle := by
    intro φ hφ
    funext s
    rw [applyCircuit_toffoliGates hfq hfa hqa hf hq ha]
    change φ (toffoliIndex N f q a s) = φ s
    unfold toffoliIndex
    split_ifs with h
    · rw [hφ _ (by rw [qBit_flipBit_of_ne hfa]; exact h.1), hφ s h.1]
    · rfl
  flip := by
    intro φ hφ
    funext s
    rw [applyCircuit_toffoliGates hfq hfa hqa hf hq ha]
    change φ (flipBit N f (toffoliIndex N f q a s)) =
      applyGate N (controlledGate xGate q a) φ (flipBit N f s)
    rw [applyGate_cnot hqa hq ha]
    unfold toffoliIndex cnotIndex
    rw [qBit_flipBit_of_ne (Ne.symm hfq)]
    by_cases hf1 : qBit f s.val = 1
    · by_cases hq1 : qBit q s.val = 1
      · rw [ite_eq_left ⟨hf1, hq1⟩, ite_eq_left hq1, flipBit_comm]
      · rw [ite_eq_right (fun h => hq1 h.2), ite_eq_right hq1]
    · rw [ite_eq_right (fun h => hf1 h.1)]
      have h1 := qBit_flipBit_eq_one hf hf1
      rw [hφ _ h1]
      split_ifs
      · rw [hφ _ (by rw [qBit_flipBit_of_ne hfa]; exact h1)]
      · rw [hφ _ h1]
  base := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨controlledGate_wellFormed xGate xGate_unitary hqa hq ha, controlledGate_avoid hfq hfa⟩

/-- **Controlled sign flip.** The CNOT from $f$ into $a$ is the $X$ on $a$ controlled by $f$. -/
theorem ctrlRel_sign {N f a : ℕ} (hfa : f ≠ a) (hf0 : f ≠ 0) (ha0 : a ≠ 0) (hf : f < N)
    (ha : a < N) : CtrlRel N f [controlledGate xGate f a] [embeddedGate xGate a 0] where
  idle := by
    intro φ hφ
    funext s
    change applyGate N (controlledGate xGate f a) φ s = φ s
    rw [applyGate_cnot hfa hf ha]
    unfold cnotIndex
    split_ifs with h
    · rw [hφ _ (by rw [qBit_flipBit_of_ne hfa]; exact h), hφ s h]
    · rfl
  flip := by
    intro φ hφ
    funext s
    change applyGate N (controlledGate xGate f a) (fun s => φ (flipBit N f s)) s =
      applyGate N (embeddedGate xGate a 0) φ (flipBit N f s)
    rw [applyGate_cnot hfa hf ha, applyGate_embeddedGate_xGate ha0 ha (by omega)]
    unfold cnotIndex
    split_ifs with h
    · rw [flipBit_comm]
    · have h1 := qBit_flipBit_eq_one hf h
      rw [hφ _ h1, hφ _ (by rw [qBit_flipBit_of_ne hfa]; exact h1)]
  base := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨embeddedGate_wellFormed xGate xGate_unitary ha0 ha (by omega),
      embeddedGate_avoid hfa hf0⟩

/-- **Controlled basis change.** The basis change for one Pauli letter on qubit $q$, controlled by
$f$. -/
def ctrlBasisChangeGates (a b : ZMod 2) (f q : ℕ) : List QGate :=
  if a = 1 then
    (if b = 1 then [controlledGate sDagGate f q, controlledGate omegaH f q]
     else [controlledGate omegaH f q])
  else []

/-- **Controlled parity.** The parity contribution of one Pauli letter: a Toffoli from $f$ and $q$
into the answer qubit. -/
def ctrlParityGates (a b : ZMod 2) (f q anc : ℕ) : List QGate :=
  if a = 0 ∧ b = 0 then [] else toffoliGates f q anc

/-- **Flag-controlled per-label core.** The per-label Pauli core with every gate controlled by the
flag qubit $f$. -/
def ctrlCore {k : ℕ} (addr : Fin k → ℕ) (a b : Fin k → ZMod 2) (neg : Bool) (f anc : ℕ) :
    List QGate :=
  (List.finRange k).flatMap (fun i =>
      ctrlBasisChangeGates (a i) (b i) f (addr i) ++ ctrlParityGates (a i) (b i) f (addr i) anc) ++
    (if neg then [controlledGate xGate f anc] else [])

/-- **The controlled core is controlled.** The flag-controlled core is the per-label core controlled
by the flag. -/
theorem ctrlRel_ctrlCore {N k f anc : ℕ} {addr : Fin k → ℕ} (a b : Fin k → ZMod 2) (neg : Bool)
    (hlt : ∀ i, addr i < N) (hne : ∀ i, addr i ≠ anc) (hnf : ∀ i, addr i ≠ f) (hfa : f ≠ anc)
    (hf0 : 0 < f) (ha0 : 0 < anc) (hf : f < N) (ha : anc < N) :
    CtrlRel N f (ctrlCore addr a b neg f anc) (perLabelCore addr a b neg anc) := by
  unfold ctrlCore perLabelCore
  refine ctrlRel_append (ctrlRel_flatMap _ _ _ (fun i _ => ctrlRel_append ?_ ?_)) ?_
  · unfold ctrlBasisChangeGates basisChangeGates
    split_ifs
    · exact ctrlRel_append
        (ctrlRel_controlledGate sDagGate_unitary (Ne.symm (hnf i)) hfa (hne i) hf (hlt i) ha)
        (ctrlRel_controlledGate omegaH_unitary (Ne.symm (hnf i)) hfa (hne i) hf (hlt i) ha)
    · exact ctrlRel_controlledGate omegaH_unitary (Ne.symm (hnf i)) hfa (hne i) hf (hlt i) ha
    · exact ctrlRel_nil N f
  · unfold ctrlParityGates parityGates
    split_ifs
    · exact ctrlRel_nil N f
    · exact ctrlRel_toffoli (Ne.symm (hnf i)) hfa (hne i) hf (hlt i) ha
  · split_ifs
    · exact ctrlRel_sign hfa (by omega) (by omega) hf ha
    · exact ctrlRel_nil N f

/-- **Well-formed controlled core.** Every gate of the flag-controlled core is well-formed. -/
theorem ctrlCore_wellFormed {N k f anc : ℕ} {addr : Fin k → ℕ} (a b : Fin k → ZMod 2)
    (neg : Bool) (hlt : ∀ i, addr i < N) (hne : ∀ i, addr i ≠ anc) (hnf : ∀ i, addr i ≠ f)
    (hfa : f ≠ anc) (hf : f < N) (ha : anc < N) :
    ∀ g ∈ ctrlCore addr a b neg f anc, QGateWellFormed N g := by
  intro g hg
  unfold ctrlCore at hg
  simp only [List.mem_append, List.mem_flatMap] at hg
  rcases hg with ⟨i, _, hg | hg⟩ | hg
  · unfold ctrlBasisChangeGates at hg
    split_ifs at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact controlledGate_wellFormed sDagGate sDagGate_unitary (Ne.symm (hnf i)) hf (hlt i)
      · exact controlledGate_wellFormed omegaH omegaH_unitary (Ne.symm (hnf i)) hf (hlt i)
    · simp only [List.mem_singleton] at hg
      subst hg
      exact controlledGate_wellFormed omegaH omegaH_unitary (Ne.symm (hnf i)) hf (hlt i)
    · simp at hg
  · unfold ctrlParityGates at hg
    split_ifs at hg
    · simp at hg
    · exact toffoliGates_wellFormed (Ne.symm (hnf i)) hfa (hne i) hf (hlt i) ha g hg
  · split_ifs at hg
    · simp only [List.mem_singleton] at hg
      subst hg
      exact controlledGate_wellFormed xGate xGate_unitary hfa hf ha
    · simp at hg

/-- **Size of the controlled core.** At most $7k + 1$ gates for $k$ addressed qubits. -/
theorem ctrlCore_length_le {k : ℕ} (addr : Fin k → ℕ) (a b : Fin k → ZMod 2) (neg : Bool)
    (f anc : ℕ) : (ctrlCore addr a b neg f anc).length ≤ 7 * k + 1 := by
  unfold ctrlCore
  have hper : ∀ i : Fin k, (ctrlBasisChangeGates (a i) (b i) f (addr i) ++
      ctrlParityGates (a i) (b i) f (addr i) anc).length ≤ 7 := by
    intro i
    have h1 : (ctrlBasisChangeGates (a i) (b i) f (addr i)).length ≤ 2 := by
      unfold ctrlBasisChangeGates
      split_ifs <;> simp
    have h2 : (ctrlParityGates (a i) (b i) f (addr i) anc).length ≤ 5 := by
      unfold ctrlParityGates
      split_ifs <;> simp [toffoliGates]
    rw [List.length_append]
    omega
  have hflat : ∀ l : List (Fin k), (l.flatMap (fun i =>
      ctrlBasisChangeGates (a i) (b i) f (addr i) ++
        ctrlParityGates (a i) (b i) f (addr i) anc)).length ≤ 7 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := hper x
      omega
  have h1 := hflat (List.finRange k)
  rw [List.length_finRange] at h1
  have h2 : (if neg then [controlledGate xGate f anc] else []).length ≤ 1 := by
    split_ifs <;> simp
  rw [List.length_append]
  omega

end Cslib.Complexity.Classes.QMA.EnergyTest
