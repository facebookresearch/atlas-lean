/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.QuantumGates.GateRelabel
public import CSLibExt.Computability.Complexity.QuantumGates.ThresholdCounter
public import CSLibExt.Computability.Complexity.QMA.PerLabelMeasurement

/-!
# The k-fold threshold verifier circuit

The gate list that runs `k` parallel copies of one verifier and counts, by a threshold counter,
how many copies accept: a fan-out copies the input into each copy, the copies run side by side on
disjoint registers, the counter reads their output qubits and flips a target when at least `T` of
them are set, and an output swap moves the target to qubit `0`. On a state vanishing on the
counter work cells and target, the counter followed by the swap accepts with the Born weight of
the basis states where at least `T` copy outputs are set; this holds when `n + m + a > 0`.
Every assembled gate is well formed when every original gate is well formed on `n + m + a`
wires and `n + m + a > 0`.

This file defines the circuit and its layout facts only; the identity of its acceptance
probability with the threshold operator is a later module.

Source: C. Marriott and J. Watrous, Quantum Arthur-Merlin games, Computational Complexity 14
(2005), 122-152 (parallel repetition with a threshold).
-/

@[expose] public section

open Cslib.Complexity.Classes
namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

/-- Ancillas of the `k`-fold verifier: per copy `n` input slots and `a` ancillas, then `k + 1`
counter work cells and the counter target. -/
def kfoldAncilla (k n a : ℕ) : ℕ := k * (n + a) + (k + 2)

/-- Position of qubit `q` of copy `i`: input slot, witness block `i`, or scratch ancilla. -/
def kfoldCopyPos (k n m a i q : ℕ) : ℕ :=
  if q < n then n + k * m + i * (n + a) + q
  else if q < n + m then n + i * m + (q - n)
  else n + k * m + i * (n + a) + (q - m)

/-- First counter work cell. -/
def kfoldWorkBase (k n m a : ℕ) : ℕ := n + k * m + k * (n + a)

/-- Counter target, the last qubit of the register. -/
def kfoldTarget (k n m a : ℕ) : ℕ := kfoldWorkBase k n m a + (k + 1)

/-- Counter layout: input `i` is the output qubit of copy `i`, work cell `j` is `base + j`. -/
def kfoldCounterLayout (k n m a : ℕ) : Fin (k + 1 + QuantumGates.thresholdWork k) → ℕ :=
  fun j => if j.val < k then kfoldCopyPos k n m a j.val 0
    else if j.val = k then kfoldTarget k n m a
    else kfoldWorkBase k n m a + (j.val - (k + 1))

/-- Fan-out of the input into the input slots of every copy. -/
def kfoldFanoutGates (k n m a : ℕ) : List QGate :=
  (List.range k).flatMap fun i => (List.range n).map fun q =>
    QuantumGates.controlledGate QuantumGates.xGate q (kfoldCopyPos k n m a i q)

/-- The `k` relocated copies of the verifier, copy `0` first. -/
def kfoldCopyGates (k n m a : ℕ) (gs : List QGate) : List QGate :=
  (List.range k).flatMap fun i => gs.map (QuantumGates.relabelGate (kfoldCopyPos k n m a i))

/-- **The `k`-fold threshold verifier**: fan-out, copies, threshold-`T` counter, output swap. -/
def kfoldGates (k T n m a : ℕ) (gs : List QGate) : List QGate :=
  kfoldFanoutGates k n m a ++ (kfoldCopyGates k n m a gs ++
    (QuantumGates.thresholdCounterGates k T (kfoldCounterLayout k n m a) ++
      [outputSwap (kfoldTarget k n m a)]))

private theorem kfoldBlockEq {w i i' r r' : ℕ} (hw : 0 < w)
    (hr : r < w) (hr' : r' < w) (h : i * w + r = i' * w + r') :
    i = i' ∧ r = r' := by
  have h1 : (i * w + r) / w = i := by
    rw [add_comm (i * w) r, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt hr, zero_add]
  have h2 : (i' * w + r') / w = i' := by
    rw [add_comm (i' * w) r', Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt hr', zero_add]
  rw [h] at h1
  rw [h2] at h1
  cases h1
  exact ⟨rfl, by omega⟩

/-- A block with index `i < k` and width `w` ends within `k` blocks of width `w`. -/
private theorem kfoldBlockLe {w i k : ℕ} (hi : i < k) :
    i * w + w ≤ k * w := by
  have h := Nat.mul_le_mul_right w (show i + 1 ≤ k by omega)
  rwa [Nat.add_mul, Nat.one_mul] at h

/-- The definitional inequality obtained by unfolding `kfoldWorkBase`. It proves no bound
    on copy slots by itself; the slot bound itself is proved by `kfoldCopyPos_mem`. -/
private theorem kfoldWorkBase_ge {k n m a : ℕ} :
    n + k * m + k * (n + a) ≤ kfoldWorkBase k n m a := by
  simp only [kfoldWorkBase]
  grind

/-- For a copy index `i < k`, copy positions are injective within that copy on all
    natural wire indices `q, q'` (dropping `q, q' < n + m + a` is derived here). -/
theorem kfoldCopyPos_injOn {k n m a i : ℕ} (hi : i < k) :
    ∀ q q', q ≠ q' →
      kfoldCopyPos k n m a i q ≠ kfoldCopyPos k n m a i q' := by
  intro q q' hne heq
  simp only [kfoldCopyPos] at heq
  by_cases h1 : q < n <;> by_cases h2 : q < n + m <;>
    by_cases h3 : q' < n <;> by_cases h4 : q' < n + m
  all_goals simp only [h1, h2, h3, h4, ite_true, ite_false] at heq
  all_goals have hleM : i * m + m ≤ k * m := kfoldBlockLe hi
  all_goals omega

/-- For `i < k` and `q < n + m + a`, the copy position lies in
    `[n, kfoldWorkBase k n m a)`. -/
theorem kfoldCopyPos_mem {k n m a i q : ℕ} (hi : i < k) (hq : q < n + m + a) :
    n ≤ kfoldCopyPos k n m a i q ∧ kfoldCopyPos k n m a i q < kfoldWorkBase k n m a := by
  simp only [kfoldCopyPos]
  by_cases h1 : q < n <;> by_cases h2 : q < n + m
  all_goals simp only [h1, h2, ite_true, ite_false]
  all_goals have hleA : i * (n + a) + (n + a) ≤ k * (n + a) := kfoldBlockLe hi
  all_goals have hleM : i * m + m ≤ k * m := kfoldBlockLe hi
  all_goals have hwb : n + k * m + k * (n + a) ≤ kfoldWorkBase k n m a :=
    kfoldWorkBase_ge
  all_goals exact ⟨by omega, by omega⟩

/-- For distinct copy indices `i, i' < k` and local wires `q, q' < n + m + a`,
    the position sets of the two copies are disjoint. -/
theorem kfoldCopyPos_ne {k n m a i i' q q' : ℕ} (hi : i < k) (hi' : i' < k) (hii' : i ≠ i')
    (hq : q < n + m + a) (hq' : q' < n + m + a) :
    kfoldCopyPos k n m a i q ≠ kfoldCopyPos k n m a i' q' := by
  intro heq
  simp only [kfoldCopyPos] at heq
  by_cases h1 : q < n <;> by_cases h2 : q < n + m <;>
    by_cases h3 : q' < n <;> by_cases h4 : q' < n + m
  all_goals simp only [h1, h2, h3, h4, ite_true, ite_false] at heq
  all_goals have hleM : i * m + m ≤ k * m := kfoldBlockLe hi
  all_goals have hleM' : i' * m + m ≤ k * m := kfoldBlockLe hi'
  all_goals first
    | omega
    | (have heqN : i * (n + a) + q = i' * (n + a) + q' := (by omega);
        have hw : 0 < n + a := (by omega);
        have hr : q < n + a := (by omega);
        have hr' : q' < n + a := (by omega);
        obtain ⟨hii, -⟩ := kfoldBlockEq hw hr hr' heqN;
        exact hii' hii)
    | (have heqN : i * (n + a) + q = i' * (n + a) + (q' - m) := (by omega);
        have hw : 0 < n + a := (by omega);
        have hr : q < n + a := (by omega);
        have hr' : q' - m < n + a := (by omega);
        obtain ⟨hii, -⟩ := kfoldBlockEq hw hr hr' heqN;
        exact hii' hii)
    | (have heqN : i * (n + a) + (q - m) = i' * (n + a) + q' := (by omega);
        have hw : 0 < n + a := (by omega);
        have hr : q - m < n + a := (by omega);
        have hr' : q' < n + a := (by omega);
        obtain ⟨hii, -⟩ := kfoldBlockEq hw hr hr' heqN;
        exact hii' hii)
    | (have heqN : i * (n + a) + (q - m) = i' * (n + a) + (q' - m) := (by omega);
        have hw : 0 < n + a := (by omega);
        have hr : q - m < n + a := (by omega);
        have hr' : q' - m < n + a := (by omega);
        obtain ⟨hii, -⟩ := kfoldBlockEq hw hr hr' heqN;
        exact hii' hii)
    | (have heqN : i * m + (q - n) = i' * m + (q' - n) := (by omega);
        have hw : 0 < m := (by omega);
        have hr : q - n < m := (by omega);
        have hr' : q' - n < m := (by omega);
        obtain ⟨hii, -⟩ := kfoldBlockEq hw hr hr' heqN;
        exact hii' hii)

/-- Equal copy outputs force equal indices. Uses `hx`, `hy` for the copy
bounds, `hN` for the output-qubit bound, and `h` for the equation. -/
private theorem kfoldInIn {k n m a x y : ℕ} (hx : x < k) (hy : y < k)
    (hN : 0 < n + m + a)
    (h : kfoldCopyPos k n m a x 0 = kfoldCopyPos k n m a y 0) : x = y := by
  by_contra hne
  exact kfoldCopyPos_ne hx hy hne hN hN h

/-- A copy output below the work base cannot equal the target. Uses `hx`
for the copy bound, `hN` for the output-qubit bound, and `h` for the
equation. -/
private theorem kfoldInTarget {k n m a x : ℕ} (hx : x < k) (hN : 0 < n + m + a)
    (h : kfoldCopyPos k n m a x 0 = kfoldTarget k n m a) : False := by
  have hmem := (kfoldCopyPos_mem hx hN).2
  simp only [kfoldTarget, QuantumGates.thresholdWork] at h
  omega

/-- A copy output below the work base cannot equal a work cell. Uses `hx`
for the copy bound, `hN` for the output-qubit bound, and `h` for the
equation. -/
private theorem kfoldInWork {k n m a x c : ℕ} (hx : x < k) (hN : 0 < n + m + a)
    (h : kfoldCopyPos k n m a x 0 = kfoldWorkBase k n m a + c) : False := by
  have hmem := (kfoldCopyPos_mem hx hN).2
  omega

/-- The target above the work cells cannot equal a work cell. Uses
`hbB` for the layout bound and `h` for the equation. -/
private theorem kfoldTargetWork {k n m a : ℕ}
    {y : Fin (k + 1 + QuantumGates.thresholdWork k)}
    (hbB : y.val < k + 1 + QuantumGates.thresholdWork k)
    (h : kfoldTarget k n m a = kfoldWorkBase k n m a + (y.val - (k + 1))) :
    False := by
  simp only [kfoldTarget, QuantumGates.thresholdWork] at h hbB
  omega

/-- Layout on an input index. Uses `hj` for the input range. -/
private theorem kfoldLayoutIn {k n m a : ℕ}
    {j : Fin (k + 1 + QuantumGates.thresholdWork k)} (hj : j.val < k) :
    kfoldCounterLayout k n m a j = kfoldCopyPos k n m a j.val 0 := by
  simp only [kfoldCounterLayout, hj, ite_true]

/-- Layout on the target index. Uses `hj` to exclude the inputs and
`hj'` for the target index. -/
private theorem kfoldLayoutTarget {k n m a : ℕ}
    {j : Fin (k + 1 + QuantumGates.thresholdWork k)} (hj : ¬ j.val < k)
    (hj' : j.val = k) :
    kfoldCounterLayout k n m a j = kfoldTarget k n m a := by
  simp only [kfoldCounterLayout, hj, ite_false]
  exact ite_eq_left hj'

/-- Layout on a work index. Uses `hj` to exclude the inputs and `hj'`
to exclude the target. -/
private theorem kfoldLayoutWork {k n m a : ℕ}
    {j : Fin (k + 1 + QuantumGates.thresholdWork k)} (hj : ¬ j.val < k)
    (hj' : j.val ≠ k) :
    kfoldCounterLayout k n m a j =
      kfoldWorkBase k n m a + (j.val - (k + 1)) := by
  simp only [kfoldCounterLayout, hj, ite_false]
  exact ite_eq_right hj'

theorem kfoldCounterLayout_injective {k n m a : ℕ} (hN : 0 < n + m + a) :
    Function.Injective (kfoldCounterLayout k n m a) := by
  intro a b hab
  by_cases ha : a.val < k <;> by_cases hb : b.val < k
  · rw [kfoldLayoutIn ha, kfoldLayoutIn hb] at hab
    exact Fin.ext (kfoldInIn ha hb hN hab)
  · by_cases hb' : b.val = k
    · rw [kfoldLayoutIn ha, kfoldLayoutTarget hb hb'] at hab
      exact False.elim (kfoldInTarget ha hN hab)
    · rw [kfoldLayoutIn ha, kfoldLayoutWork hb hb'] at hab
      exact False.elim (kfoldInWork ha hN hab)
  · by_cases ha' : a.val = k
    · rw [kfoldLayoutTarget ha ha', kfoldLayoutIn hb] at hab
      exact False.elim (kfoldInTarget hb hN hab.symm)
    · rw [kfoldLayoutWork ha ha', kfoldLayoutIn hb] at hab
      exact False.elim (kfoldInWork hb hN hab.symm)
  · by_cases ha' : a.val = k <;> by_cases hb' : b.val = k
    · rw [kfoldLayoutTarget ha ha', kfoldLayoutTarget hb hb'] at hab
      exact Fin.ext (by omega)
    · rw [kfoldLayoutTarget ha ha', kfoldLayoutWork hb hb'] at hab
      exact False.elim (kfoldTargetWork b.isLt hab)
    · rw [kfoldLayoutWork ha ha', kfoldLayoutTarget hb hb'] at hab
      exact False.elim (kfoldTargetWork a.isLt hab.symm)
    · rw [kfoldLayoutWork ha ha', kfoldLayoutWork hb hb'] at hab
      exact Fin.ext (by omega)

theorem kfoldCounterLayout_lt {k n m a : ℕ} (j : Fin (k + 1 + QuantumGates.thresholdWork k)) :
    kfoldCounterLayout k n m a j < n + k * m + kfoldAncilla k n a := by
  by_cases hj : j.val < k
  · rw [kfoldLayoutIn hj]
    simp only [kfoldCopyPos]
    by_cases h1 : (0 : ℕ) < n <;> by_cases h2 : (0 : ℕ) < n + m
    all_goals simp only [h1, h2, ite_true, ite_false]
    all_goals simp only [kfoldAncilla]
    all_goals have hle : j.val * (n + a) + (n + a) ≤ k * (n + a) :=
      kfoldBlockLe hj
    all_goals have hleM : j.val * m + m ≤ k * m := kfoldBlockLe hj
    all_goals omega
  · by_cases hj' : j.val = k
    · rw [kfoldLayoutTarget hj hj']
      simp only [kfoldTarget, kfoldWorkBase, kfoldAncilla,
        QuantumGates.thresholdWork]
      have hY : k * (n + m + a) = k * m + k * (n + a) := by ring
      omega
    · rw [kfoldLayoutWork hj hj']
      have hjB := j.isLt
      simp only [kfoldWorkBase, kfoldAncilla, QuantumGates.thresholdWork] at hjB ⊢
      have hY : k * (n + m + a) = k * m + k * (n + a) := by ring
      omega

/-- Fanout CNOTs are well formed. Uses `hg` for gate membership. -/
private theorem kfoldFanoutWf {k n m a : ℕ} {g : QGate}
    (hg : g ∈ kfoldFanoutGates k n m a) :
    QGateWellFormed (n + k * m + kfoldAncilla k n a) g := by
  simp only [kfoldFanoutGates, List.mem_flatMap, List.mem_map,
    List.mem_range] at hg
  obtain ⟨i, hi, q, hq, hgq⟩ := hg
  subst hgq
  have hq' : q < n + m + a := by omega
  have hmem := kfoldCopyPos_mem hi hq'
  have hY : k * (n + m + a) = k * m + k * (n + a) := by ring
  simp only [kfoldWorkBase, kfoldAncilla] at hmem ⊢
  exact QuantumGates.controlledGate_wellFormed _
    QuantumGates.xGate_unitary (by omega) (by omega) (by omega)

private theorem kfoldCopyWf {k n m a : ℕ} {gs : List QGate} {g : QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (n + m + a) g)
    (hg : g ∈ kfoldCopyGates k n m a gs) :
    QGateWellFormed (n + k * m + kfoldAncilla k n a) g := by
  simp only [kfoldCopyGates, List.flatMap_def] at hg
  obtain ⟨l, hl, gmem⟩ := List.mem_flatten.mp hg
  obtain ⟨i, hi, hil⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hi
  rw [← hil] at gmem
  obtain ⟨g₀, hg₀, hgeq⟩ := List.mem_map.mp gmem
  rw [← hgeq]
  obtain ⟨hlt, hub, -⟩ := hgs g₀ hg₀
  have h1 : g₀.1 < n + m + a := lt_trans hlt hub
  have hne : kfoldCopyPos k n m a i g₀.1 ≠ kfoldCopyPos k n m a i g₀.2.1 :=
    kfoldCopyPos_injOn hi _ _ (ne_of_lt hlt)
  have hY : k * (n + m + a) = k * m + k * (n + a) := by ring
  have h₁ : kfoldCopyPos k n m a i g₀.1 < n + k * m + kfoldAncilla k n a := by
    have hmem := (kfoldCopyPos_mem hi h1).2
    simp only [kfoldWorkBase, kfoldAncilla] at hmem ⊢
    omega
  have h₂ : kfoldCopyPos k n m a i g₀.2.1 < n + k * m + kfoldAncilla k n a := by
    have hmem := (kfoldCopyPos_mem hi hub).2
    simp only [kfoldWorkBase, kfoldAncilla] at hmem ⊢
    omega
  exact QuantumGates.qGateWellFormed_relabelGate (hgs g₀ hg₀) hne h₁ h₂

/-- Counter gates are well formed. Uses `hN` for layout injectivity and
`hg` for gate membership. -/
private theorem kfoldCounterWf {k T n m a : ℕ} {g : QGate} (hN : 0 < n + m + a)
    (hg : g ∈ QuantumGates.thresholdCounterGates k T
      (kfoldCounterLayout k n m a)) :
    QGateWellFormed (n + k * m + kfoldAncilla k n a) g :=
  QuantumGates.thresholdCounterGates_wellFormed
    (kfoldCounterLayout_injective hN) (fun i => kfoldCounterLayout_lt i) g hg

/-- The output swap is well formed. Uses `hg` for gate membership. -/
private theorem kfoldSwapWf {k n m a : ℕ} {g : QGate}
    (hg : g = (0, kfoldTarget k n m a, QuantumGates.swapEntries)) :
    QGateWellFormed (n + k * m + kfoldAncilla k n a) g := by
  subst hg
  have hY : k * (n + m + a) = k * m + k * (n + a) := by ring
  refine QuantumGates.qGateWellFormed_swap ?_ ?_
  · simp only [kfoldTarget, kfoldWorkBase, QuantumGates.thresholdWork]
    omega
  · simp only [kfoldTarget, kfoldWorkBase, kfoldAncilla,
      QuantumGates.thresholdWork]
    omega

/-- Every gate of the `k`-fold verifier is well formed when every original gate is
    well formed on `n + m + a` wires and `n + m + a > 0`. -/
theorem kfoldGates_wellFormed {k T n m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (n + m + a) g) (hN : 0 < n + m + a) :
    ∀ g ∈ kfoldGates k T n m a gs, QGateWellFormed (n + k * m + kfoldAncilla k n a) g := by
  intro g hg
  simp only [kfoldGates, List.mem_append, List.mem_singleton] at hg
  repeat
    (first
      | exact kfoldFanoutWf hg
      | exact kfoldCopyWf hgs hg
      | exact kfoldCounterWf hN hg
      | exact kfoldSwapWf hg
      | (rcases hg with hg | hg))

/-- Flipping a non-input bit preserves the input count. -/
private theorem count_flipBit_eq {N k : ℕ}
    {L : Fin (k + 1 + QuantumGates.thresholdWork k) → ℕ}
    {q : ℕ}
    (hq : ∀ i : Fin k,
      L (Fin.castAdd (QuantumGates.thresholdWork k)
        (Fin.castSucc i)) ≠ q)
    (t : Fin (2 ^ N)) :
    QuantumGates.thresholdInputCount k L (QuantumGates.flipBit N q t) =
      QuantumGates.thresholdInputCount k L t := by
  unfold QuantumGates.thresholdInputCount
  have hbit : ∀ i : Fin k,
      qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
        (Fin.castSucc i))) (QuantumGates.flipBit N q t).val =
        qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
          (Fin.castSucc i))) t.val := fun i =>
    QuantumGates.qBit_flipBit_of_ne (hq i) t
  simp only [hbit]

/-- The counter flip is an involution for injective layouts. -/
private theorem flip_involutive {N k T : ℕ}
    {L : Fin (k + 1 + QuantumGates.thresholdWork k) → ℕ}
    (hL : Function.Injective L) (t : Fin (2 ^ N)) :
    QuantumGates.thresholdCounterFlip N k T L
        (QuantumGates.thresholdCounterFlip N k T L t) = t := by
  have hidx : ∀ i : Fin k,
      Fin.castAdd (QuantumGates.thresholdWork k) (Fin.castSucc i) ≠
        Fin.castAdd (QuantumGates.thresholdWork k)
          (Fin.last k) := by
    intro i hcon
    have h1 : (Fin.castAdd (QuantumGates.thresholdWork k)
        (Fin.castSucc i)).val =
        (Fin.castAdd (QuantumGates.thresholdWork k)
          (Fin.last k)).val := congrArg Fin.val hcon
    simp at h1
    omega
  have hq : ∀ i : Fin k,
      L (Fin.castAdd (QuantumGates.thresholdWork k)
        (Fin.castSucc i)) ≠
        L (Fin.castAdd (QuantumGates.thresholdWork k)
          (Fin.last k)) := fun i h => hidx i (hL h)
  unfold QuantumGates.thresholdCounterFlip
  by_cases hc : T ≤ QuantumGates.thresholdInputCount k L t
  · have hcount : QuantumGates.thresholdInputCount k L
        (QuantumGates.flipBit N (L (Fin.castAdd
          (QuantumGates.thresholdWork k) (Fin.last k))) t) =
        QuantumGates.thresholdInputCount k L t :=
      count_flipBit_eq hq t
    simp only [ite_eq_left hc, hcount, QuantumGates.flipBit_flipBit]
  · simp only [ite_eq_right hc]

/-- **Counter readout.** On a state vanishing whenever the target or a work cell is set, with an
    injective layout whose addresses are all below `N` and a counter target distinct from
    qubit `0`, the counter followed by the output swap accepts with the Born weight of the basis
    states in which at least `T` counter inputs are set. -/
theorem acceptProb_applyCircuit_thresholdCounterGates_outputSwap {N k T : ℕ}
    {L : Fin (k + 1 + QuantumGates.thresholdWork k) → ℕ} (hL : Function.Injective L)
    (hLN : ∀ i, L i < N) (htgt : 0 < L (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k)))
    (φ : Fin (2 ^ N) → ℂ)
    (hφ : ∀ s : Fin (2 ^ N),
      (qBit (L (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k))) s.val = 1 ∨
        ∃ j : Fin (QuantumGates.thresholdWork k), qBit (L (Fin.natAdd (k + 1) j)) s.val = 1) →
        φ s = 0) :
    acceptProb (applyCircuit N (QuantumGates.thresholdCounterGates k T L ++
        [outputSwap (L (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k)))]) φ) =
      ∑ s : Fin (2 ^ N),
        if (T : ℝ) ≤ acceptCount (fun i : Fin k =>
            decide (qBit (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.castSucc i)))
              s.val = 1))
        then (starRingEnd ℂ (φ s) * φ s).re else 0 := by
  have hψ : ∀ s : Fin (2 ^ N),
      (∃ j : Fin (QuantumGates.thresholdWork k),
        qBit (L (Fin.natAdd (k + 1) j)) s.val = 1) →
        φ s = 0 := fun s hex => hφ s (Or.inr hex)
  have htgtN : L (Fin.castAdd (QuantumGates.thresholdWork k)
      (Fin.last k)) < N :=
    hLN (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k))
  have hsplit := applyCircuit_append N
    (QuantumGates.thresholdCounterGates k T L)
    [outputSwap (L (Fin.castAdd (QuantumGates.thresholdWork k)
      (Fin.last k)))] φ
  have hswap := acceptProb_outputSwap htgt htgtN
    (applyCircuit N (QuantumGates.thresholdCounterGates k T L) φ)
  have hcounter : ∀ t : Fin (2 ^ N),
      applyCircuit N (QuantumGates.thresholdCounterGates k T L)
        φ t =
        φ (QuantumGates.thresholdCounterFlip N k T L t) :=
    fun t => QuantumGates.applyCircuit_thresholdCounterGates
      hL hLN φ hψ t
  have hinv : ∀ t : Fin (2 ^ N),
      QuantumGates.thresholdCounterFlip N k T L
        (QuantumGates.thresholdCounterFlip N k T L t) = t :=
    fun t => flip_involutive hL t
  have hbij : Function.Bijective
      (QuantumGates.thresholdCounterFlip N k T L) :=
    Function.Involutive.bijective hinv
  rw [hsplit, hswap]
  simp only [hcounter]
  have hfg : ∀ s : Fin (2 ^ N),
      (if qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
          (Fin.last k)))
          (QuantumGates.thresholdCounterFlip N k T L s).val = 1
        then (starRingEnd ℂ (φ s) * φ s).re else 0) =
        (if qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
            (Fin.last k)))
            (QuantumGates.thresholdCounterFlip N k T L s).val = 1
          then (starRingEnd ℂ (φ (QuantumGates.thresholdCounterFlip
            N k T L (QuantumGates.thresholdCounterFlip N k T L s))) *
            φ (QuantumGates.thresholdCounterFlip N k T L
              (QuantumGates.thresholdCounterFlip N k T L s))).re
          else 0) := by
    intro s
    rw [hinv s]
  have hreindex :
      (∑ s : Fin (2 ^ N),
        if qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
            (Fin.last k)))
            (QuantumGates.thresholdCounterFlip N k T L s).val
            = 1
          then (starRingEnd ℂ (φ s) * φ s).re else 0) =
        ∑ s : Fin (2 ^ N),
          if qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
              (Fin.last k))) s.val = 1
            then (starRingEnd ℂ (φ (QuantumGates.thresholdCounterFlip
              N k T L s)) *
              φ (QuantumGates.thresholdCounterFlip N k T L s)).re
            else 0 :=
    Fintype.sum_bijective
      (QuantumGates.thresholdCounterFlip N k T L) hbij _ _ hfg
  have hpoint : ∀ s : Fin (2 ^ N),
      (if qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
          (Fin.last k)))
          (QuantumGates.thresholdCounterFlip N k T L s).val
          = 1
        then (starRingEnd ℂ (φ s) * φ s).re else 0) =
        (if (T : ℝ) ≤ acceptCount (fun i : Fin k =>
            decide (qBit (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.castSucc i)))
              s.val = 1))
          then (starRingEnd ℂ (φ s) * φ s).re else 0) := by
    intro s
    have hbridge :
        (QuantumGates.thresholdInputCount k L s : ℝ) =
          acceptCount (fun i : Fin k =>
            decide (qBit (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.castSucc i)))
              s.val = 1)) :=
      QuantumGates.thresholdInputCount_cast_eq_acceptCount L s
    by_cases hc :
        T ≤ QuantumGates.thresholdInputCount k L s
    · have hac : (T : ℝ) ≤ acceptCount (fun i : Fin k =>
            decide (qBit (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.castSucc i)))
              s.val = 1)) := by
        rw [← hbridge]
        exact Nat.cast_le.mpr hc
      rw [ite_eq_left hac]
      have hflip :
          QuantumGates.thresholdCounterFlip N k T L s =
            QuantumGates.flipBit N (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.last k)))
              s := by
        unfold QuantumGates.thresholdCounterFlip
        rw [ite_eq_left hc]
      rw [hflip]
      have hself := QuantumGates.qBit_flipBit_self htgtN s
      have h01 : qBit (L (Fin.castAdd
          (QuantumGates.thresholdWork k) (Fin.last k)))
          s.val = 0 ∨
          qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
            (Fin.last k))) s.val = 1 := by
        have hall : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        exact hall _
      rcases h01 with h0 | h1
      · have hbit1 : qBit (L (Fin.castAdd
            (QuantumGates.thresholdWork k) (Fin.last k)))
            (QuantumGates.flipBit N (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.last k)))
              s).val = 1 := by
          rw [hself, h0]
          decide
        rw [ite_eq_left hbit1]
      · have hφ0 : φ s = 0 := hφ s (Or.inl h1)
        have hbit0 : qBit (L (Fin.castAdd
            (QuantumGates.thresholdWork k) (Fin.last k)))
            (QuantumGates.flipBit N (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.last k)))
              s).val = 0 := by
          rw [hself, h1]
          decide
        have hne : qBit (L (Fin.castAdd
            (QuantumGates.thresholdWork k) (Fin.last k)))
            (QuantumGates.flipBit N (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.last k)))
              s).val ≠ 1 := by
          rw [hbit0]
          decide
        rw [ite_eq_right hne, hφ0]
        simp
    · have hac : ¬ (T : ℝ) ≤ acceptCount (fun i : Fin k =>
            decide (qBit (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.castSucc i)))
              s.val = 1)) := by
        rw [← hbridge]
        exact fun h => hc (Nat.cast_le.mp h)
      rw [ite_eq_right hac]
      have hflip :
          QuantumGates.thresholdCounterFlip N k T L s = s := by
        unfold QuantumGates.thresholdCounterFlip
        rw [ite_eq_right hc]
      rw [hflip]
      by_cases ht : qBit (L (Fin.castAdd
          (QuantumGates.thresholdWork k) (Fin.last k)))
          s.val = 1
      · have hφ0 : φ s = 0 := hφ s (Or.inl ht)
        rw [ite_eq_left ht, hφ0]
        simp
      · rw [ite_eq_right ht]
  have hsum :
      (∑ s : Fin (2 ^ N),
        if qBit (L (Fin.castAdd (QuantumGates.thresholdWork k)
            (Fin.last k)))
            (QuantumGates.thresholdCounterFlip N k T L s).val
            = 1
          then (starRingEnd ℂ (φ s) * φ s).re else 0) =
        ∑ s : Fin (2 ^ N),
          if (T : ℝ) ≤ acceptCount (fun i : Fin k =>
            decide (qBit (L (Fin.castAdd
              (QuantumGates.thresholdWork k) (Fin.castSucc i)))
              s.val = 1))
          then (starRingEnd ℂ (φ s) * φ s).re else 0 :=
    Fintype.sum_congr _ _ hpoint
  exact hreindex.symm.trans hsum

/-- Pullback along mapped pair lists, from the singleton pullback for every pair. -/
private theorem applyCircuit_map_pullback (N : ℕ) (pairs : List (ℕ × ℕ))
    (mkGate : ℕ × ℕ → QGate) (Φ : Fin (2 ^ N) → ℂ)
    (u : Fin (2 ^ N))
    (hgate : ∀ p ∈ pairs, ∀ (Ψ : Fin (2 ^ N) → ℂ) (t : Fin (2 ^ N)),
      applyCircuit N [mkGate p] Ψ t = Ψ (QuantumGates.cnotIndex N p.1 p.2 t)) :
    applyCircuit N (pairs.map mkGate) Φ u =
      Φ (pairs.foldr (fun p t => QuantumGates.cnotIndex N p.1 p.2 t) u) := by
  revert Φ u hgate
  induction pairs with
  | nil =>
      intro Φ u hgate
      simp only [List.map_nil, applyCircuit, List.foldl_nil, List.foldr_nil]
  | cons p ps ih =>
      intro Φ u hgate
      have hgate' : ∀ q ∈ ps, ∀ (Ψ : Fin (2 ^ N) → ℂ) (t : Fin (2 ^ N)),
          applyCircuit N [mkGate q] Ψ t =
            Ψ (QuantumGates.cnotIndex N q.1 q.2 t) :=
        fun q hq Ψ t => hgate q (List.mem_cons.mpr (Or.inr hq)) Ψ t
      have hcons : applyCircuit N (mkGate p :: ps.map mkGate) Φ =
          applyCircuit N (ps.map mkGate) (applyCircuit N [mkGate p] Φ) := by
        simp only [applyCircuit, List.foldl_cons, List.foldl_nil]
      have hpair := hgate p List.mem_cons_self Φ
        (ps.foldr (fun p t => QuantumGates.cnotIndex N p.1 p.2 t) u)
      simp only [List.map_cons, hcons, ih _ _ hgate', hpair, List.foldr_cons]

/-- **Fan-out action.** The fan-out pulls back along the index map that adds input bit `q` into
input slot `q` of every copy. -/
theorem applyCircuit_kfoldFanoutGates {k n m a : ℕ}
    (Φ : Fin (2 ^ (n + k * m + kfoldAncilla k n a)) → ℂ)
    (u : Fin (2 ^ (n + k * m + kfoldAncilla k n a))) :
    applyCircuit (n + k * m + kfoldAncilla k n a) (kfoldFanoutGates k n m a) Φ u =
      Φ (((List.range k).flatMap fun i => (List.range n).map fun q =>
          (q, kfoldCopyPos k n m a i q)).foldr
        (fun p t => QuantumGates.cnotIndex (n + k * m + kfoldAncilla k n a) p.1 p.2 t) u) := by
  have hlist : kfoldFanoutGates k n m a =
      (((List.range k).flatMap fun i => (List.range n).map fun q =>
        (q, kfoldCopyPos k n m a i q)).map fun p =>
        QuantumGates.controlledGate QuantumGates.xGate p.1 p.2) := by
    simp only [kfoldFanoutGates, List.flatMap_def, List.map_flatten,
      List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun q _ => rfl
  rw [hlist]
  refine applyCircuit_map_pullback _ _ _ _ _ ?_
  intro p hpmem Ψ t
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hpmem
  obtain ⟨i, hi, q, hq, hpq⟩ := hpmem
  subst hpq
  have hq' : q < n + m + a := by omega
  have hmem := kfoldCopyPos_mem hi hq'
  have hY : k * (n + m + a) = k * m + k * (n + a) := by ring
  have hpos : kfoldCopyPos k n m a i q = n + k * m + i * (n + a) + q := by
    simp only [kfoldCopyPos, if_pos hq]
  have hN : n + k * m + kfoldAncilla k n a = n + k * m + (k * (n + a) + (k + 2)) := by
    simp only [kfoldAncilla]
  simp only [kfoldWorkBase, kfoldAncilla] at hmem ⊢
  simp only [applyCircuit]
  exact QuantumGates.applyGate_cnot (by omega) (by omega) (by omega) _ _

end Cslib.Complexity.Classes.QMA
