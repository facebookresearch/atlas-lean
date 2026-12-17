/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.GateAction

/-!
# Multiply-controlled NOT with clean ancillas

For `k ≥ 1` control qubits `ctrls`, a target qubit `t` and `k - 2` ancilla qubits `ws` (none when
`k ≤ 2`), pairwise distinct and below `N`, the gate list `mcnotGates ctrls t ws` flips the target
exactly when every control reads `1`, on every state whose ancillas read `0`, and leaves the
ancillas at `0`. For one control it is a CNOT and for two the five-gate Toffoli list. For `k ≥ 3`
a ladder of Toffoli lists writes the AND of the first `j + 2` controls into ancilla `j`, one
Toffoli list from the last ancilla and the last control flips the target, and the ladder is
undone: `2k - 3` Toffoli lists, `10k - 15` encoded 2-local gates. On ancillas that do not read `0`
the list is in general not the multiply-controlled NOT.

Source: M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
University Press, 2000, Section 4.3, Figure 4.10 (compute and uncompute with work qubits in state
`0`, there `k - 1` of them and a final controlled operation). Computing the last AND directly into
the target, which saves one work qubit, is not from the cited source.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

/-! ## The multiply-controlled NOT permutation -/

/-- **Multiply-controlled NOT on basis indices:** when every qubit in `ctrls` reads `1`, apply
the bit flip at `t`; when some control does not read `1`, the index is left unchanged. That flip
changes bit `t` when `t < N` and is the identity when `t` is at or beyond `N` (for example at
`N = 1`, no controls, `t = 1`, state `0`, it does not flip). With no controls the condition is
vacuous, so it applies that flip. For `t` outside `ctrls` it is an involution
(`mcnotIndex_mcnotIndex`), hence a permutation of basis indices. -/
def mcnotIndex (N : ℕ) (ctrls : List ℕ) (t : ℕ) (s : Fin (2 ^ N)) : Fin (2 ^ N) :=
  if ∀ q ∈ ctrls, qBit q s.val = 1 then flipBit N t s else s

/-- With one control, `mcnotIndex` is the CNOT index map. -/
theorem mcnotIndex_singleton (N a t : ℕ) : mcnotIndex N [a] t = cnotIndex N a t := by
  funext s
  simp only [mcnotIndex, cnotIndex, List.forall_mem_singleton]

/-- With two controls, `mcnotIndex` is the Toffoli index map. -/
theorem mcnotIndex_pair (N a b t : ℕ) : mcnotIndex N [a, b] t = toffoliIndex N a b t := by
  funext s
  simp only [mcnotIndex, toffoliIndex]
  by_cases h : qBit a s.val = 1 ∧ qBit b s.val = 1
  · have hmem : ∀ q ∈ [a, b], qBit q s.val = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact h.1
      · exact h.2
    simp only [ite_eq_left hmem, ite_eq_left h]
  · have hmem : ¬∀ q ∈ [a, b], qBit q s.val = 1 := by
      intro hall
      refine h ⟨hall a ?_, hall b ?_⟩
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl))
    simp only [ite_eq_right hmem, ite_eq_right h]

/-- `mcnotIndex` changes no qubit other than the target. -/
theorem qBit_mcnotIndex_of_ne {N q t : ℕ} (ctrls : List ℕ) (hqt : q ≠ t) (s : Fin (2 ^ N)) :
    qBit q (mcnotIndex N ctrls t s).val = qBit q s.val := by
  simp only [mcnotIndex]
  by_cases h : ∀ q ∈ ctrls, qBit q s.val = 1
  · simp only [ite_eq_left h, qBit_flipBit_of_ne hqt s]
  · simp only [ite_eq_right h]

/-- `mcnotIndex` adds the AND of the controls to the target bit,
for a target `t < N` inside the register. -/
theorem qBit_mcnotIndex_self {N t : ℕ} (ctrls : List ℕ) (htN : t < N) (s : Fin (2 ^ N)) :
    qBit t (mcnotIndex N ctrls t s).val =
      qBit t s.val + (if ∀ q ∈ ctrls, qBit q s.val = 1 then 1 else 0) := by
  simp only [mcnotIndex]
  by_cases h : ∀ q ∈ ctrls, qBit q s.val = 1
  · simp only [ite_eq_left h, qBit_flipBit_self htN s]
  · simp only [ite_eq_right h, add_zero]

/-- For a target outside the controls, `mcnotIndex` is an involution. -/
theorem mcnotIndex_mcnotIndex {N t : ℕ} {ctrls : List ℕ} (ht : t ∉ ctrls) (s : Fin (2 ^ N)) :
    mcnotIndex N ctrls t (mcnotIndex N ctrls t s) = s := by
  simp only [mcnotIndex]
  by_cases h : ∀ q ∈ ctrls, qBit q s.val = 1
  · simp only [ite_eq_left h]
    have h2 : ∀ q ∈ ctrls, qBit q (flipBit N t s).val = 1 := by
      intro q hq
      have hqt : q ≠ t := fun he => ht (he ▸ hq)
      calc qBit q (flipBit N t s).val = qBit q s.val := qBit_flipBit_of_ne hqt s
        _ = 1 := h q hq
    simp only [ite_eq_left h2, flipBit_flipBit]
  · simp only [ite_eq_right h]

/-! ## The gate list -/

/-- **Clean-ancilla ladder** for at least two controls: `a` holds the AND of the controls
processed so far (at the start, the first control), `c :: cs` are the remaining controls, `t` is
the target and `ws` the unused ancillas. With no control after `c` it is the five-gate Toffoli
list from `a, c` to `t`. Otherwise a Toffoli list writes `a ∧ c` into the first ancilla `w`, the
ladder continues from `w`, and the same Toffoli list returns `w` to its value. It is meant for
`ws.length = cs.length`; any call, top-level or recursive, which still has a control after `c`
(the list `cs` is nonempty) but has no ancilla left (the list `ws` is empty) returns the empty
list; Toffoli pairs already emitted by outer calls remain, so the whole list need not be empty,
and one outer pair around an empty inner call still has ten gates. The AND, write and uncompute
reading assumes clean, distinct, in-range wires. -/
def mcnotLadder : ℕ → ℕ → List ℕ → ℕ → List ℕ → List QGate
  | a, c, [], t, _ => toffoliGates a c t
  | a, c, c' :: cs, t, w :: ws =>
      toffoliGates a c w ++ (mcnotLadder w c' cs t ws ++ toffoliGates a c w)
  | _, _, _ :: _, _, [] => []

/-- **Multiply-controlled NOT gate list** with controls `ctrls`, target `t` and clean ancillas
`ws`: a CNOT for one control, `mcnotLadder` for two or more (the five-gate Toffoli list for
exactly two), and `[]` for none. It is meant for `ws.length = ctrls.length - 2` with the
controls, the target and the ancillas pairwise distinct and below `N`. -/
def mcnotGates : List ℕ → ℕ → List ℕ → List QGate
  | [], _, _ => []
  | [a], t, _ => [controlledGate xGate a t]
  | a :: c :: cs, t, ws => mcnotLadder a c cs t ws

private theorem mcnotLadder_nodup_step {a c c' t w : ℕ} {cs ws : List ℕ}
    (h : (a :: c :: c' :: cs ++ t :: w :: ws).Nodup) : (w :: c' :: cs ++ t :: ws).Nodup := by
  rw [List.nodup_append] at h
  obtain ⟨hleft, hright, hdis⟩ := h
  rw [List.nodup_cons] at hleft
  obtain ⟨-, hleft⟩ := hleft
  rw [List.nodup_cons] at hleft
  obtain ⟨-, hleft⟩ := hleft
  rw [List.nodup_cons] at hright
  obtain ⟨htnw, hright⟩ := hright
  rw [List.nodup_cons] at hright
  obtain ⟨hwnws, hws⟩ := hright
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, hleft⟩
    intro hcon
    have hwleft : w ∈ a :: c :: c' :: cs :=
      List.mem_cons_of_mem a (List.mem_cons_of_mem c hcon)
    have hwright : w ∈ t :: w :: ws := List.mem_cons_of_mem t List.mem_cons_self
    exact hdis w hwleft w hwright rfl
  · rw [List.nodup_cons]
    refine ⟨?_, hws⟩
    simp only [List.mem_cons] at htnw ⊢
    exact fun h => htnw (Or.inr h)
  · intro x hx y hy
    have hym : y ∈ t :: w :: ws := by
      simp only [List.mem_cons] at hy ⊢
      cases hy with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (Or.inr h)
    simp only [List.mem_cons] at hx
    cases hx with
    | inl h =>
      subst h
      simp only [List.mem_cons] at hy
      cases hy with
      | inl h =>
        subst h
        intro hcon
        apply htnw
        rw [← hcon]
        exact List.mem_cons_self
      | inr h =>
        intro hcon
        apply hwnws
        rw [hcon]
        exact h
    | inr hx =>
      cases hx with
      | inl h =>
        rw [h]
        have hxleft : c' ∈ a :: c :: c' :: cs :=
          List.mem_cons_of_mem a (List.mem_cons_of_mem c List.mem_cons_self)
        exact hdis c' hxleft y hym
      | inr hx =>
        have hxleft : x ∈ a :: c :: c' :: cs :=
          List.mem_cons_of_mem a (List.mem_cons_of_mem c
            (List.mem_cons_of_mem c' hx))
        exact hdis x hxleft y hym

/-- Every index of the inner ladder context lies in the outer ladder context. -/
private theorem mcnotLadder_subset_step {a c c' t w : ℕ} {cs ws : List ℕ} :
    (w :: c' :: cs ++ t :: ws) ⊆ (a :: c :: c' :: cs ++ t :: w :: ws) := by
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  cases hx with
  | inl hx =>
    cases hx with
    | inl h => subst h; simp
    | inr hx =>
      cases hx with
      | inl h => subst h; simp
      | inr h =>
        exact List.mem_append_left _ (List.mem_cons_of_mem a (List.mem_cons_of_mem c
          (List.mem_cons_of_mem c' h)))
  | inr hx =>
    cases hx with
    | inl h => subst h; simp
    | inr h =>
      exact List.mem_append_right _ (List.mem_cons_of_mem t (List.mem_cons_of_mem w h))
private theorem mcnotLadder_wellFormed_aux (N t : ℕ) (cs : List ℕ) :
    ∀ (a c : ℕ) (ws : List ℕ),
      (a :: c :: cs ++ t :: ws).Nodup →
      (∀ q ∈ a :: c :: cs ++ t :: ws, q < N) →
      ∀ g ∈ mcnotLadder a c cs t ws, QGateWellFormed N g := by
  induction cs with
  | nil =>
    intro a c ws hnd hN g hg
    simp only [List.cons_append, List.nil_append] at hnd hN
    obtain ⟨ha, h1⟩ := List.nodup_cons.mp hnd
    obtain ⟨hc, -⟩ := List.nodup_cons.mp h1
    simp only [List.mem_cons, not_or] at ha hc
    have hac : a ≠ c := by tauto
    have hat : a ≠ t := by tauto
    have hct : c ≠ t := by tauto
    have haN : a < N := hN a (by simp)
    have hcN : c < N := hN c (by simp)
    have htN : t < N := hN t (by simp)
    simp only [mcnotLadder] at hg
    exact toffoliGates_wellFormed hac hat hct haN hcN htN g hg
  | cons c' cs ih =>
    intro a c ws hnd hN g hg
    cases ws with
    | nil =>
      simp only [mcnotLadder] at hg
      simp at hg
    | cons w wsTail =>
      simp only [List.cons_append] at hnd hN
      simp only [mcnotLadder, List.mem_append] at hg
      obtain ⟨ha, h1⟩ := List.nodup_cons.mp hnd
      obtain ⟨hc, -⟩ := List.nodup_cons.mp h1
      simp only [List.mem_cons, List.mem_append, not_or] at ha hc
      have hac : a ≠ c := by tauto
      have haw : a ≠ w := by tauto
      have hcw : c ≠ w := by tauto
      have haN : a < N := hN a (by simp)
      have hcN : c < N := hN c (by simp)
      have hwN : w < N := hN w (by simp)
      rcases hg with hg | hg | hg
      · exact toffoliGates_wellFormed hac haw hcw haN hcN hwN g hg
      · have hndI : (w :: c' :: cs ++ t :: wsTail).Nodup :=
          mcnotLadder_nodup_step hnd
        have hsub : (w :: c' :: cs ++ t :: wsTail) ⊆
            (a :: c :: c' :: cs ++ t :: w :: wsTail) :=
          mcnotLadder_subset_step
        have hN' : ∀ q ∈ w :: c' :: cs ++ t :: wsTail, q < N :=
          fun q hq => hN q (hsub hq)
        exact ih w c' wsTail hndI hN' g hg
      · exact toffoliGates_wellFormed hac haw hcw haN hcN hwN g hg

/-- Every gate of the clean-ancilla ladder is well-formed when the ladder
context `a :: c :: cs ++ t :: ws` is nodup and below `N`. From the
explicit-binder induction above. -/
private theorem mcnotLadder_wellFormed {N a c t : ℕ} {cs ws : List ℕ}
    (hnd : (a :: c :: cs ++ t :: ws).Nodup)
    (hN : ∀ q ∈ a :: c :: cs ++ t :: ws, q < N) :
    ∀ g ∈ mcnotLadder a c cs t ws, QGateWellFormed N g :=
  mcnotLadder_wellFormed_aux N t cs a c ws hnd hN

/-- Explicit-binder induction for the ladder gate-count lemma below: with as
many ancillas as remaining controls, the ladder has `10 * cs.length + 5`
gates. By induction on `cs`, using `List.length_append` and the five-gate
Toffoli length. -/
private theorem mcnotLadder_length_aux (t : ℕ) (cs : List ℕ) :
    ∀ (a c : ℕ) (ws : List ℕ), ws.length = cs.length →
      (mcnotLadder a c cs t ws).length = 10 * cs.length + 5 := by
  induction cs with
  | nil =>
    intro a c ws hlen
    have h5 : (toffoliGates a c t).length = 5 := rfl
    simp only [mcnotLadder, List.length_nil]
    omega
  | cons c' cs ih =>
    intro a c ws hlen
    cases ws with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons w wsTail =>
      have hlen' : wsTail.length = cs.length := by
        simp only [List.length_cons] at hlen
        omega
      have ih' := ih w c' wsTail hlen'
      have h5 : (toffoliGates a c w).length = 5 := rfl
      simp only [mcnotLadder, List.length_append, ih', h5, List.length_cons]
      omega

/-- **Ladder gate count:** with as many ancillas as remaining controls, the
ladder has `10 * cs.length + 5` gates. From the explicit-binder induction
above. -/
private theorem mcnotLadder_length {a c t : ℕ} {cs ws : List ℕ}
    (hlen : ws.length = cs.length) :
    (mcnotLadder a c cs t ws).length = 10 * cs.length + 5 :=
  mcnotLadder_length_aux t cs a c ws hlen

/-- Explicit-binder induction for the ladder linear-size lemma below: the
ladder has at most `10 * cs.length + 5` gates for any ancillas. By induction
on `cs`, using `List.length_append`. -/
private theorem mcnotLadder_length_le_aux (t : ℕ) (cs : List ℕ) :
    ∀ (a c : ℕ) (ws : List ℕ),
      (mcnotLadder a c cs t ws).length ≤ 10 * cs.length + 5 := by
  induction cs with
  | nil =>
    intro a c ws
    have h5 : (toffoliGates a c t).length = 5 := rfl
    simp only [mcnotLadder, List.length_nil]
    omega
  | cons c' cs ih =>
    intro a c ws
    cases ws with
    | nil =>
      simp only [mcnotLadder, List.length_nil]
      omega
    | cons w wsTail =>
      have ih' := ih w c' wsTail
      have h5 : (toffoliGates a c w).length = 5 := rfl
      simp only [mcnotLadder, List.length_append, h5, List.length_cons]
      omega

/-- **Ladder linear size:** the ladder has at most `10 * cs.length + 5` gates
for any ancillas. From the explicit-binder induction above. -/
private theorem mcnotLadder_length_le (a c : ℕ) (cs : List ℕ) (t : ℕ)
    (ws : List ℕ) :
    (mcnotLadder a c cs t ws).length ≤ 10 * cs.length + 5 :=
  mcnotLadder_length_le_aux t cs a c ws

/-- Pullback of `mcnotLadder` on every basis index. -/
private def mcnotLadderIndex (N : ℕ) : ℕ → ℕ → List ℕ → ℕ → List ℕ → Fin (2 ^ N) → Fin (2 ^ N)
  | a, c, [], t, _, s => toffoliIndex N a c t s
  | a, c, c' :: cs, t, w :: ws, s =>
      toffoliIndex N a c w (mcnotLadderIndex N w c' cs t ws (toffoliIndex N a c w s))
  | _, _, _ :: _, _, [], s => s

private theorem qBit_toffoliIndex_of_ne {N a b c q : ℕ} (hqc : q ≠ c)
    (s : Fin (2 ^ N)) :
    qBit q (toffoliIndex N a b c s).val = qBit q s.val := by
  unfold toffoliIndex
  by_cases hcond : qBit a s.val = 1 ∧ qBit b s.val = 1
  · rw [ite_eq_left hcond, qBit_flipBit_of_ne hqc s]
  · rw [ite_eq_right hcond]

/-- A `Fin 2` value distinct from `0` equals `1`. -/
private theorem fin_two_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 :=
  Fin.forall_fin_two (p := fun i => i ≠ 0 → i = 1).mpr
    ⟨fun h0 => absurd rfl h0, fun _ => rfl⟩ x h

/-- `toffoliIndex` commutes with flipping a bit distinct from both controls and the target. -/
private theorem toffoliIndex_flipBit_comm {N a b c q : ℕ} (hqa : q ≠ a) (hqb : q ≠ b)
    (hqc : q ≠ c) (s : Fin (2 ^ N)) :
    toffoliIndex N a b c (flipBit N q s) = flipBit N q (toffoliIndex N a b c s) := by
  unfold toffoliIndex
  have ha : qBit a (flipBit N q s).val = qBit a s.val :=
    qBit_flipBit_of_ne hqa.symm s
  have hb : qBit b (flipBit N q s).val = qBit b s.val :=
    qBit_flipBit_of_ne hqb.symm s
  rw [ha, hb]
  by_cases h : qBit a s.val = 1 ∧ qBit b s.val = 1
  · rw [ite_eq_left h, ite_eq_left h, flipBit_comm]
  · rw [ite_eq_right h, ite_eq_right h]

/-- On pairwise distinct in-range indices, `mcnotLadder` acts as pullback along
`mcnotLadderIndex`. -/
private theorem applyCircuit_mcnotLadder {N a c t : ℕ} {cs ws : List ℕ}
    (hnd : (a :: c :: cs ++ t :: ws).Nodup) (hN : ∀ q ∈ a :: c :: cs ++ t :: ws, q < N)
    (ψ : Fin (2 ^ N) → ℂ) (s : Fin (2 ^ N)) :
    applyCircuit N (mcnotLadder a c cs t ws) ψ s = ψ (mcnotLadderIndex N a c cs t ws s) := by
  revert hnd hN ψ s
  induction cs generalizing a c ws with
  | nil =>
    intro hnd hN ψ s
    simp only [mcnotLadder, mcnotLadderIndex]
    rw [List.nodup_append] at hnd
    obtain ⟨hleft, -, hdis⟩ := hnd
    rw [List.nodup_cons] at hleft
    obtain ⟨ha, -⟩ := hleft
    have hac : a ≠ c := by
      intro hcon
      apply ha
      rw [hcon]
      simp [List.mem_cons]
    have hat : a ≠ t :=
      hdis a (by simp) t (by simp)
    have hct : c ≠ t :=
      hdis c (by simp) t (by simp)
    have haN : a < N := hN a (by simp)
    have hcN : c < N := hN c (by simp)
    have htN : t < N := hN t (by simp)
    have h := congrFun (applyCircuit_toffoliGates hac hat hct haN hcN htN ψ) s
    simpa [toffoliPerm] using h
  | cons c' cs ih =>
    intro hnd hN ψ s
    cases ws with
    | nil =>
      simp only [mcnotLadder, mcnotLadderIndex, applyCircuit, List.foldl_nil]
    | cons w ws =>
      have hnd' : (w :: c' :: cs ++ t :: ws).Nodup := mcnotLadder_nodup_step hnd
      have hN' : ∀ q ∈ w :: c' :: cs ++ t :: ws, q < N :=
        fun q hq => hN q (mcnotLadder_subset_step hq)
      rw [List.nodup_append] at hnd
      obtain ⟨hleft, -, hdis⟩ := hnd
      rw [List.nodup_cons] at hleft
      obtain ⟨ha, hleft⟩ := hleft
      rw [List.nodup_cons] at hleft
      obtain ⟨-, -⟩ := hleft
      have hac : a ≠ c := by
        intro hcon
        apply ha
        rw [hcon]
        simp [List.mem_cons]
      have haw : a ≠ w :=
        hdis a (by simp) w (by simp)
      have hcw : c ≠ w :=
        hdis c (by simp) w (by simp)
      have haN : a < N := hN a (by simp)
      have hcN : c < N := hN c (by simp)
      have hwN : w < N := hN w (by simp)
      have hA : ∀ φ, applyCircuit N (toffoliGates a c w) φ =
          toffoliPerm N a c w φ :=
        fun φ => applyCircuit_toffoliGates hac haw hcw haN hcN hwN φ
      have hIH := ih hnd' hN' (toffoliPerm N a c w ψ) (toffoliIndex N a c w s)
      simp only [mcnotLadder, mcnotLadderIndex]
      rw [applyCircuit_append, applyCircuit_append, hA, hA]
      show (applyCircuit N (mcnotLadder w c' cs t ws) (toffoliPerm N a c w ψ))
        (toffoliIndex N a c w s) = _
      rw [hIH]
      simp only [toffoliPerm]

/-- On pairwise distinct indices, `mcnotLadderIndex` is an involution. -/
private theorem mcnotLadderIndex_involutive {N a c t : ℕ} {cs ws : List ℕ}
    (hnd : (a :: c :: cs ++ t :: ws).Nodup) (s : Fin (2 ^ N)) :
    mcnotLadderIndex N a c cs t ws (mcnotLadderIndex N a c cs t ws s) = s := by
  revert hnd s
  induction cs generalizing a c ws with
  | nil =>
    intro hnd s
    simp only [mcnotLadderIndex]
    rw [List.nodup_append] at hnd
    obtain ⟨-, -, hdis⟩ := hnd
    have hat : a ≠ t := hdis a (by simp) t (by simp)
    have hct : c ≠ t := hdis c (by simp) t (by simp)
    exact toffoliIndex_toffoliIndex hat hct s
  | cons c' cs ih =>
    intro hnd s
    cases ws with
    | nil =>
      simp only [mcnotLadderIndex]
    | cons w ws =>
      have hnd' : (w :: c' :: cs ++ t :: ws).Nodup := mcnotLadder_nodup_step hnd
      rw [List.nodup_append] at hnd
      obtain ⟨-, -, hdis⟩ := hnd
      have haw : a ≠ w := hdis a (by simp) w (by simp)
      have hcw : c ≠ w := hdis c (by simp) w (by simp)
      have hτ : ∀ x, toffoliIndex N a c w (toffoliIndex N a c w x) = x :=
        fun x => toffoliIndex_toffoliIndex haw hcw x
      have hσ : ∀ x, mcnotLadderIndex N w c' cs t ws
          (mcnotLadderIndex N w c' cs t ws x) = x :=
        fun x => ih hnd' x
      simp only [mcnotLadderIndex, hτ, hσ]

/-- On clean ancillas of matching length with pairwise distinct in-range indices,
`mcnotLadderIndex` equals `mcnotIndex`. -/
private theorem mcnotLadderIndex_of_clean {N a c t : ℕ} {cs ws : List ℕ}
    (hlen : ws.length = cs.length) (hnd : (a :: c :: cs ++ t :: ws).Nodup)
    (hN : ∀ q ∈ a :: c :: cs ++ t :: ws, q < N) (s : Fin (2 ^ N))
    (hs : ∀ w ∈ ws, qBit w s.val = 0) :
    mcnotLadderIndex N a c cs t ws s = mcnotIndex N (a :: c :: cs) t s := by
  revert hlen hnd hN s hs
  induction cs generalizing a c ws with
  | nil =>
    intro hlen hnd hN s hs
    cases ws with
    | nil =>
      simp only [mcnotLadderIndex]
      exact (congrFun (mcnotIndex_pair N a c t) s).symm
    | cons w ws =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  | cons c' cs ih =>
    intro hlen hnd hN s hs
    cases ws with
    | nil =>
      simp only [List.length_nil, List.length_cons] at hlen
      omega
    | cons w ws =>
      have hlen' : ws.length = cs.length := by
        simp only [List.length_cons] at hlen
        exact Nat.add_right_cancel hlen
      have hnd' : (w :: c' :: cs ++ t :: ws).Nodup := mcnotLadder_nodup_step hnd
      have hN' : ∀ q ∈ w :: c' :: cs ++ t :: ws, q < N :=
        fun q hq => hN q (mcnotLadder_subset_step hq)
      rw [List.nodup_append] at hnd
      obtain ⟨-, hright, hdis⟩ := hnd
      rw [List.nodup_cons] at hright
      obtain ⟨htnw, hright⟩ := hright
      rw [List.nodup_cons] at hright
      obtain ⟨hwnws, -⟩ := hright
      have haw : a ≠ w := hdis a (by simp) w (by simp)
      have hcw : c ≠ w := hdis c (by simp) w (by simp)
      have hta : t ≠ a := (hdis a (by simp) t (by simp)).symm
      have htc : t ≠ c := (hdis c (by simp) t (by simp)).symm
      have htw : t ≠ w := by
        intro hcon
        apply htnw
        rw [hcon]
        exact List.mem_cons_self
      have hwN : w < N := hN w (by simp)
      have hqne : ∀ q ∈ c' :: cs, q ≠ w := by
        intro q hq
        exact hdis q (List.mem_cons_of_mem a (List.mem_cons_of_mem c hq)) w
          (List.mem_cons_of_mem t List.mem_cons_self)
      have hw0 : qBit w s.val = 0 := hs w List.mem_cons_self
      have hclean₁ : ∀ w' ∈ ws, qBit w' (toffoliIndex N a c w s).val = 0 := by
        intro w' hw'
        have hne : w' ≠ w := by
          intro hcon
          rw [hcon] at hw'
          exact hwnws hw'
        unfold toffoliIndex
        by_cases hcond : qBit a s.val = 1 ∧ qBit c s.val = 1
        · rw [ite_eq_left hcond, qBit_flipBit_of_ne hne s]
          exact hs w' (List.mem_cons_of_mem w hw')
        · rw [ite_eq_right hcond]
          exact hs w' (List.mem_cons_of_mem w hw')
      have hw1 : qBit w (toffoliIndex N a c w s).val
          = (if qBit a s.val = 1 ∧ qBit c s.val = 1 then 1 else 0) := by
        have h01 : (0 : Fin 2) + 1 = 1 := by decide
        unfold toffoliIndex
        by_cases hcond : qBit a s.val = 1 ∧ qBit c s.val = 1
        · rw [ite_eq_left hcond, ite_eq_left hcond, qBit_flipBit_self hwN s,
            hw0, h01]
        · rw [ite_eq_right hcond, ite_eq_right hcond, hw0]
      have hwiff : qBit w (toffoliIndex N a c w s).val = 1 ↔
          (qBit a s.val = 1 ∧ qBit c s.val = 1) := by
        have h01ne : (0 : Fin 2) ≠ 1 := by decide
        rw [hw1]
        constructor
        · intro hcon
          by_cases hcond : qBit a s.val = 1 ∧ qBit c s.val = 1
          · exact hcond
          · rw [ite_eq_right hcond] at hcon
            exact absurd hcon h01ne
        · intro hcond
          rw [ite_eq_left hcond]
      have hcond : (∀ q ∈ w :: c' :: cs, qBit q (toffoliIndex N a c w s).val = 1) ↔
          (∀ q ∈ a :: c :: c' :: cs, qBit q s.val = 1) := by
        constructor
        · intro h q hq
          simp only [List.mem_cons] at hq
          cases hq with
          | inl hqa =>
            rw [hqa]
            exact (hwiff.mp (h w List.mem_cons_self)).1
          | inr hq =>
            cases hq with
            | inl hqc =>
              rw [hqc]
              exact (hwiff.mp (h w List.mem_cons_self)).2
            | inr hq =>
              cases hq with
              | inl hqc' =>
                rw [hqc']
                have hqw := h c' (List.mem_cons_of_mem w List.mem_cons_self)
                rwa [qBit_toffoliIndex_of_ne (hqne c' List.mem_cons_self) s] at hqw
              | inr hq =>
                have hmem : q ∈ c' :: cs := List.mem_cons_of_mem c' hq
                have hqw := h q (List.mem_cons_of_mem w hmem)
                rwa [qBit_toffoliIndex_of_ne (hqne q hmem) s] at hqw
        · intro h q hq
          simp only [List.mem_cons] at hq
          cases hq with
          | inl hqw =>
            rw [hqw]
            exact hwiff.mpr ⟨h a (by simp), h c (by simp)⟩
          | inr hq =>
            cases hq with
            | inl hqc' =>
              rw [hqc']
              have hqw := h c' (List.mem_cons_of_mem a (List.mem_cons_of_mem c
                List.mem_cons_self))
              rw [qBit_toffoliIndex_of_ne (hqne c' List.mem_cons_self) s]
              exact hqw
            | inr hq =>
              have hmem : q ∈ c' :: cs := List.mem_cons_of_mem c' hq
              have hqw := h q (List.mem_cons_of_mem a (List.mem_cons_of_mem c hmem))
              rw [qBit_toffoliIndex_of_ne (hqne q hmem) s]
              exact hqw
      have hIH := ih hlen' hnd' hN' (toffoliIndex N a c w s) hclean₁
      simp only [mcnotLadderIndex]
      rw [hIH]
      by_cases hfull : ∀ q ∈ a :: c :: c' :: cs, qBit q s.val = 1
      · have hmid : ∀ q ∈ w :: c' :: cs,
            qBit q (toffoliIndex N a c w s).val = 1 := hcond.mpr hfull
        have hflip : mcnotIndex N (w :: c' :: cs) t (toffoliIndex N a c w s)
            = flipBit N t (toffoliIndex N a c w s) := by
          unfold mcnotIndex
          rw [ite_eq_left hmid]
        have hRHS : mcnotIndex N (a :: c :: c' :: cs) t s = flipBit N t s := by
          unfold mcnotIndex
          rw [ite_eq_left hfull]
        rw [hflip, hRHS, toffoliIndex_flipBit_comm hta htc htw,
          toffoliIndex_toffoliIndex haw hcw s]
      · have hmid : ¬ ∀ q ∈ w :: c' :: cs,
            qBit q (toffoliIndex N a c w s).val = 1 :=
          fun h => hfull (hcond.mp h)
        have hnoflip : mcnotIndex N (w :: c' :: cs) t (toffoliIndex N a c w s)
            = toffoliIndex N a c w s := by
          unfold mcnotIndex
          rw [ite_eq_right hmid]
        have hRHS : mcnotIndex N (a :: c :: c' :: cs) t s = s := by
          unfold mcnotIndex
          rw [ite_eq_right hfull]
        rw [hnoflip, hRHS]
        exact toffoliIndex_toffoliIndex haw hcw s

/-- Every gate of the multiply-controlled NOT list is well-formed when the controls, the target
and the ancillas are pairwise distinct and below `N`, for any number of ancillas. -/
theorem mcnotGates_wellFormed {N : ℕ} {ctrls ws : List ℕ} {t : ℕ}
    (hnd : (ctrls ++ t :: ws).Nodup) (hN : ∀ q ∈ ctrls ++ t :: ws, q < N) :
    ∀ g ∈ mcnotGates ctrls t ws, QGateWellFormed N g := by
  rcases ctrls with _ | ⟨a, _ | ⟨c, cs⟩⟩
  · intro g hg
    simp only [mcnotGates] at hg
    simp at hg
  · simp only [List.cons_append, List.nil_append] at hnd hN
    intro g hg
    simp only [mcnotGates, List.mem_singleton] at hg
    subst hg
    obtain ⟨ha, h1⟩ := List.nodup_cons.mp hnd
    obtain ⟨ht, -⟩ := List.nodup_cons.mp h1
    simp only [List.mem_cons, not_or] at ha ht
    have hat : a ≠ t := by tauto
    have haN : a < N := hN a (by simp)
    have htN : t < N := hN t (by simp)
    exact controlledGate_wellFormed xGate xGate_unitary hat haN htN
  · simp only [List.cons_append] at hnd hN
    simp only [mcnotGates]
    exact mcnotLadder_wellFormed hnd hN

/-- **Gate count:** for `k ≥ 2` controls and `k - 2` ancillas the flat gate list has length
`10 k - 15` encoded 2-local gates. -/
theorem mcnotGates_length {ctrls ws : List ℕ} (t : ℕ) (h2 : 2 ≤ ctrls.length)
    (hws : ws.length = ctrls.length - 2) :
    (mcnotGates ctrls t ws).length = 10 * ctrls.length - 15 := by
  rcases ctrls with _ | ⟨a, _ | ⟨c, cs⟩⟩
  · simp at h2
  · simp at h2
  · simp only [mcnotGates]
    have hlen : ws.length = cs.length := by
      simp only [List.length_cons] at hws
      omega
    rw [mcnotLadder_length hlen]
    simp only [List.length_cons]
    omega

/-- **Linear size:** the list has at most `10 k` gates for `k` controls, whatever the ancillas. -/
theorem mcnotGates_length_le (ctrls : List ℕ) (t : ℕ) (ws : List ℕ) :
    (mcnotGates ctrls t ws).length ≤ 10 * ctrls.length := by
  rcases ctrls with _ | ⟨a, _ | ⟨c, cs⟩⟩
  · simp only [mcnotGates, List.length_nil]
    omega
  · simp only [mcnotGates, List.length_cons, List.length_nil]
    omega
  · simp only [mcnotGates]
    have h := mcnotLadder_length_le a c cs t ws
    simp only [List.length_cons]
    omega

/-- **Exact action on clean ancillas:** let `ctrls` be nonempty, `ws` have `ctrls.length - 2`
entries, and the controls, the target and the ancillas be pairwise distinct and below `N`. On
every state vanishing wherever some ancilla reads `1`, the multiply-controlled NOT list is the
pullback along `mcnotIndex`. -/
theorem applyCircuit_mcnotGates {N : ℕ} {ctrls ws : List ℕ} {t : ℕ} (hne : ctrls ≠ [])
    (hws : ws.length = ctrls.length - 2) (hnd : (ctrls ++ t :: ws).Nodup)
    (hN : ∀ q ∈ ctrls ++ t :: ws, q < N) (ψ : Fin (2 ^ N) → ℂ)
    (hψ : ∀ s : Fin (2 ^ N), (∃ w ∈ ws, qBit w s.val = 1) → ψ s = 0) (s : Fin (2 ^ N)) :
    applyCircuit N (mcnotGates ctrls t ws) ψ s = ψ (mcnotIndex N ctrls t s) := by
  revert hne hws hnd hN ψ hψ s
  cases ctrls with
  | nil =>
    intro hne hws hnd hN ψ hψ s
    exact absurd rfl hne
  | cons a ctrls =>
    cases ctrls with
    | nil =>
      intro hne hws hnd hN ψ hψ s
      simp only [mcnotGates, applyCircuit, List.foldl_cons, List.foldl_nil]
      rw [List.nodup_append] at hnd
      obtain ⟨-, -, hdis⟩ := hnd
      have hat : a ≠ t := hdis a (by simp) t (by simp)
      have haN : a < N := hN a (by simp)
      have htN : t < N := hN t (by simp)
      rw [applyGate_cnot hat haN htN]
      have hsing := congrFun (mcnotIndex_singleton N a t) s
      rw [hsing]
    | cons c cs =>
      intro hne hws hnd hN ψ hψ s
      have hlen : ws.length = cs.length := by
        have hL : (a :: c :: cs).length = cs.length + 2 := rfl
        rw [hL, Nat.add_sub_cancel] at hws
        exact hws
      simp only [mcnotGates]
      rw [applyCircuit_mcnotLadder hnd hN]
      by_cases hclean : ∀ w ∈ ws, qBit w s.val = 0
      · rw [mcnotLadderIndex_of_clean hlen hnd hN s hclean]
      · have htnw : t ∉ ws := by
          have hndc := hnd
          rw [List.nodup_append] at hndc
          obtain ⟨-, htw, -⟩ := hndc
          rw [List.nodup_cons] at htw
          obtain ⟨htnw, -⟩ := htw
          exact htnw
        have hdirty : ∃ w ∈ ws, qBit w s.val = 1 := by
          by_contra hcon
          apply hclean
          intro w hw
          by_contra hwne0
          apply hcon
          exact ⟨w, hw, fin_two_eq_one_of_ne_zero hwne0⟩
        obtain ⟨w, hw, hw1⟩ := hdirty
        have hwt : w ≠ t := by
          intro hcon
          apply htnw
          rw [← hcon]
          exact hw
        have hRHS : ψ (mcnotIndex N (a :: c :: cs) t s) = 0 := by
          apply hψ
          exact ⟨w, hw, by rw [qBit_mcnotIndex_of_ne (a :: c :: cs) hwt s]; exact hw1⟩
        have hLHS : ψ (mcnotLadderIndex N a c cs t ws s) = 0 := by
          apply hψ
          by_contra hcon
          have hσclean : ∀ w ∈ ws,
              qBit w (mcnotLadderIndex N a c cs t ws s).val = 0 := by
            intro w hw
            by_contra hwne0
            apply hcon
            exact ⟨w, hw, fin_two_eq_one_of_ne_zero hwne0⟩
          have hinv := mcnotLadderIndex_involutive hnd s
          have hcl := mcnotLadderIndex_of_clean hlen hnd hN _ hσclean
          have hcontra : qBit w s.val = 0 := by
            calc qBit w s.val
                = qBit w (mcnotLadderIndex N a c cs t ws
                    (mcnotLadderIndex N a c cs t ws s)).val := by rw [hinv]
              _ = qBit w (mcnotIndex N (a :: c :: cs) t
                    (mcnotLadderIndex N a c cs t ws s)).val := by rw [hcl]
              _ = qBit w (mcnotLadderIndex N a c cs t ws s).val :=
                    qBit_mcnotIndex_of_ne (a :: c :: cs) hwt _
              _ = 0 := hσclean w hw
          rw [hcontra] at hw1
          exact absurd hw1 (by decide : (0 : Fin 2) ≠ 1)
        rw [hLHS, hRHS]

/-- **Basis states:** when the control list is nonempty, the ancilla list has `ctrls.length - 2`
entries, with none for one or two controls, the controls, target and ancillas are pairwise
distinct and below `N`, and the basis index has every ancilla bit equal to `0`, the basis vector
goes to the basis vector at the multiply-controlled NOT index. This basis case follows from the
general state theorem `applyCircuit_mcnotGates` and the involution `mcnotIndex_mcnotIndex`. The
ancilla bits of that index are separately `0` since the index changes no qubit other than the
target, by `qBit_mcnotIndex_of_ne` with distinctness and the clean hypothesis. -/
theorem applyCircuit_mcnotGates_single {N : ℕ} {ctrls ws : List ℕ} {t : ℕ} (hne : ctrls ≠ [])
    (hws : ws.length = ctrls.length - 2) (hnd : (ctrls ++ t :: ws).Nodup)
    (hN : ∀ q ∈ ctrls ++ t :: ws, q < N) (s : Fin (2 ^ N))
    (hs : ∀ w ∈ ws, qBit w s.val = 0) :
    applyCircuit N (mcnotGates ctrls t ws) (Pi.single s 1) =
      Pi.single (mcnotIndex N ctrls t s) 1 := by
  have ht : t ∉ ctrls := by
    have hndc := hnd
    rw [List.nodup_append] at hndc
    obtain ⟨-, -, hdis⟩ := hndc
    intro hcon
    exact hdis t hcon t List.mem_cons_self rfl
  have hinv : ∀ u, mcnotIndex N ctrls t (mcnotIndex N ctrls t u) = u :=
    fun u => mcnotIndex_mcnotIndex ht u
  have hψ : ∀ u : Fin (2 ^ N), (∃ w ∈ ws, qBit w u.val = 1) →
      (Pi.single s 1 : Fin (2 ^ N) → ℂ) u = 0 := by
    intro u hu
    obtain ⟨w, hw, hw1⟩ := hu
    have hune : u ≠ s := by
      intro hcon
      rw [hcon] at hw1
      rw [hs w hw] at hw1
      exact absurd hw1 (by decide : (0 : Fin 2) ≠ 1)
    rw [Pi.single_apply, ite_eq_right hune]
  funext u
  have hmain := applyCircuit_mcnotGates hne hws hnd hN (Pi.single s 1) hψ u
  rw [hmain]
  by_cases h : u = mcnotIndex N ctrls t s
  · subst h
    simp [hinv s]
  · have h' : mcnotIndex N ctrls t u ≠ s := by
      intro hcon
      apply h
      have hcon2 := congrArg (mcnotIndex N ctrls t) hcon
      rwa [hinv] at hcon2
    simp [h, h']

/-- **Ancillas return to `0`:** when the control list is nonempty, the ancilla list has
`ctrls.length - 2` entries, with none for one or two controls, the controls, target and ancillas
are pairwise distinct and below `N`, and the input state vanishes wherever some ancilla reads
`1`, the output state also vanishes wherever some ancilla reads `1`, by the action theorem
`applyCircuit_mcnotGates`. -/
theorem applyCircuit_mcnotGates_eq_zero_of_ancilla {N : ℕ} {ctrls ws : List ℕ} {t : ℕ}
    (hne : ctrls ≠ []) (hws : ws.length = ctrls.length - 2) (hnd : (ctrls ++ t :: ws).Nodup)
    (hN : ∀ q ∈ ctrls ++ t :: ws, q < N) (ψ : Fin (2 ^ N) → ℂ)
    (hψ : ∀ s : Fin (2 ^ N), (∃ w ∈ ws, qBit w s.val = 1) → ψ s = 0) (s : Fin (2 ^ N))
    (hs : ∃ w ∈ ws, qBit w s.val = 1) :
    applyCircuit N (mcnotGates ctrls t ws) ψ s = 0 := by
  rw [applyCircuit_mcnotGates hne hws hnd hN ψ hψ s]
  apply hψ
  obtain ⟨w, hw, hw1⟩ := hs
  have hwt : w ≠ t := by
    have hndc := hnd
    rw [List.nodup_append] at hndc
    obtain ⟨-, htw, -⟩ := hndc
    rw [List.nodup_cons] at htw
    obtain ⟨htnw, -⟩ := htw
    intro hcon
    apply htnw
    rw [← hcon]
    exact hw
  exact ⟨w, hw, by rw [qBit_mcnotIndex_of_ne ctrls hwt s]; exact hw1⟩

end Cslib.Complexity.Classes.QuantumGates
