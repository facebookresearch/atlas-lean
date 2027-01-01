/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.EnergyTest.IndexRegister
public import CSLibExt.Computability.Complexity.QuantumGates.MultiControlledNot

/-!
# Pattern-controlled NOT

A pattern is a list of constraints $(q, v)$: qubit $q$ must read the bit $v$. The
pattern-controlled NOT gate list flips a target qubit $f$ exactly when every constraint of the
pattern holds, on every state whose clean ancillas read $0$: the zero-constraints are turned into
one-constraints by $X$ gates on both sides of a multiply-controlled NOT. With no constraint it is a
single $X$ on the target (with a spectator qubit). Its action is the pullback along the map of
basis indices that flips $f$ where the pattern holds, and on a branch state over a kept index
register the constraints on index qubits are evaluated in each branch.

Source: M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
University Press, 2000, Section 4.3 (controlled operations conditioned on `0` by conjugating with
`X`, and Figure 4.10).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

/-- **Boolean as a bit.** True is the bit $1$ and false the bit $0$. -/
def bitOf (v : Bool) : Fin 2 := if v then 1 else 0

/-- **Distinct bits.** Distinct Booleans give distinct bits. -/
theorem bitOf_inj {a b : Bool} : bitOf a = bitOf b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- **Zero-constraint flips.** $X$ gates on the qubits constrained to read $0$, with the target as
spectator. -/
def zeroFlips (cs : List (ℕ × Bool)) (f : ℕ) : List QGate :=
  ((cs.filter (fun c => !c.2)).map Prod.fst).map (fun q => embeddedGate xGate q f)

/-- **Pattern-controlled NOT gate list.** Flip the target $f$ when every constraint of the list
$c$ holds, using the clean ancillas $w$; a single $X$ on $f$ (with a spectator qubit) when $c$ is
empty. -/
def pcnotGates (cs : List (ℕ × Bool)) (f spec : ℕ) (ws : List ℕ) : List QGate :=
  if cs = [] then [embeddedGate xGate f spec]
  else zeroFlips cs f ++ mcnotGates (cs.map Prod.fst) f (ws.take (cs.length - 2)) ++
    zeroFlips cs f

/-- **Pattern-controlled NOT on basis indices.** Flip qubit $f$ when every constraint holds. -/
def pcIndex (N : ℕ) (cs : List (ℕ × Bool)) (f : ℕ) (s : Fin (2 ^ N)) : Fin (2 ^ N) :=
  if ∀ c ∈ cs, qBit c.1 s.val = bitOf c.2 then flipBit N f s else s

/-- Flip every qubit of `qs`. -/
private def flipAll (N : ℕ) (qs : List ℕ) (s : Fin (2 ^ N)) : Fin (2 ^ N) :=
  qs.foldr (flipBit N) s

private theorem fin2_add_one_add_one (x : Fin 2) : x + 1 + 1 = x := by
  fin_cases x <;> decide

private theorem fin2_add_one_eq_one (x : Fin 2) : x + 1 = 1 ↔ x = 0 := by
  fin_cases x <;> decide

private theorem qBit_flipAll {N k : ℕ} {qs : List ℕ} (hnd : qs.Nodup) (hk : k < N)
    (s : Fin (2 ^ N)) :
    qBit k (flipAll N qs s).val = if k ∈ qs then qBit k s.val + 1 else qBit k s.val := by
  induction qs with
  | nil => simp [flipAll]
  | cons q qs ih =>
    obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
    change qBit k (flipBit N q (flipAll N qs s)).val = _
    by_cases hkq : k = q
    · subst hkq
      rw [qBit_flipBit_self hk, ih hnd', ite_eq_right hq, ite_eq_left List.mem_cons_self]
    · rw [qBit_flipBit_of_ne hkq, ih hnd']
      simp [hkq]

private theorem applyCircuit_xFlips {N f : ℕ} {qs : List ℕ} (hqs : ∀ q ∈ qs, q ≠ f ∧ q < N)
    (hf : f < N) (ψ : Fin (2 ^ N) → ℂ) (s : Fin (2 ^ N)) :
    applyCircuit N (qs.map (fun q => embeddedGate xGate q f)) ψ s = ψ (flipAll N qs s) := by
  induction qs generalizing ψ with
  | nil => rfl
  | cons q qs ih =>
    have hq := hqs q List.mem_cons_self
    change applyCircuit N (qs.map (fun q => embeddedGate xGate q f))
      (applyGate N (embeddedGate xGate q f) ψ) s = _
    rw [ih (fun q' hq' => hqs q' (List.mem_cons_of_mem q hq'))]
    exact applyGate_embeddedGate_xGate hq.1 hq.2 hf ψ _

private theorem nodup_zeros {cs : List (ℕ × Bool)} (hnd : (cs.map Prod.fst).Nodup) :
    ((cs.filter (fun c => !c.2)).map Prod.fst).Nodup :=
  hnd.sublist ((List.filter_sublist).map Prod.fst)

private theorem mem_zeros_iff {cs : List (ℕ × Bool)} (hnd : (cs.map Prod.fst).Nodup)
    {c : ℕ × Bool} (hc : c ∈ cs) :
    c.1 ∈ (cs.filter (fun c => !c.2)).map Prod.fst ↔ c.2 = false := by
  constructor
  · intro h
    simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨c', ⟨hc', hneg⟩, heq⟩ := h
    have := List.inj_on_of_nodup_map hnd hc' hc heq
    subst this
    simpa using hneg
  · intro h
    simp only [List.mem_map, List.mem_filter]
    exact ⟨c, ⟨hc, by simp [h]⟩, rfl⟩

private theorem zeros_subset {cs : List (ℕ × Bool)} {q : ℕ}
    (h : q ∈ (cs.filter (fun c => !c.2)).map Prod.fst) : q ∈ cs.map Prod.fst := by
  simp only [List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨c, ⟨hc, _⟩, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

/-- **Pattern-controlled NOT, exact action.** Let the constraint qubits, the target $f$ and the
ancillas be pairwise distinct and below $N$, let there be at least $|c| - 2$ ancillas for the
constraint list $c$, and let the spectator qubit differ from $f$ and be below $N$. On every state
vanishing wherever some ancilla reads $1$, the gate list is the pullback along the index map
that flips $f$ where every constraint holds. -/
theorem applyCircuit_pcnotGates {N f spec : ℕ} {cs : List (ℕ × Bool)} {ws : List ℕ}
    (hnd : (cs.map Prod.fst ++ f :: ws).Nodup) (hN : ∀ q ∈ cs.map Prod.fst ++ f :: ws, q < N)
    (hws : cs.length - 2 ≤ ws.length) (hspec : spec ≠ f) (hspecN : spec < N)
    (ψ : Fin (2 ^ N) → ℂ) (hψ : ∀ s : Fin (2 ^ N), (∃ w ∈ ws, qBit w s.val = 1) → ψ s = 0)
    (s : Fin (2 ^ N)) :
    applyCircuit N (pcnotGates cs f spec ws) ψ s = ψ (pcIndex N cs f s) := by
  have hfN : f < N := hN f (by simp)
  by_cases hcs : cs = []
  · subst hcs
    simp only [pcnotGates]
    change applyGate N (embeddedGate xGate f spec) ψ s = _
    rw [applyGate_embeddedGate_xGate (Ne.symm hspec) hfN hspecN]
    simp [pcIndex]
  · rw [pcnotGates, ite_eq_right hcs]
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨hndc, hndw, hdis⟩ := hnd'
    set ctrls := cs.map Prod.fst with hctrls
    set zs := (cs.filter (fun c => !c.2)).map Prod.fst with hzs_def
    set ws' := ws.take (cs.length - 2) with hws'_def
    have hzsnd : zs.Nodup := nodup_zeros hndc
    have hctrlN : ∀ q ∈ ctrls, q < N := fun q hq => hN q (List.mem_append_left _ hq)
    have hzs : ∀ q ∈ zs, q ≠ f ∧ q < N := by
      intro q hq
      have hqc := zeros_subset hq
      exact ⟨hdis q hqc f List.mem_cons_self, hctrlN q hqc⟩
    have hwnz : ∀ w ∈ ws, w ∉ zs := by
      intro w hw hwz
      exact hdis w (zeros_subset hwz) w (List.mem_cons_of_mem f hw) rfl
    have hwN : ∀ w ∈ ws, w < N := fun w hw =>
      hN w (List.mem_append_right _ (List.mem_cons_of_mem f hw))
    have hfz : f ∉ zs := fun hfz => (hzs f hfz).1 rfl
    have hzf : zeroFlips cs f = zs.map (fun q => embeddedGate xGate q f) := rfl
    have hne : ctrls ≠ [] := fun h => hcs (List.map_eq_nil_iff.mp h)
    have hlen' : ws'.length = ctrls.length - 2 := by
      simp only [hws'_def, hctrls, List.length_take, List.length_map]
      omega
    have hsub : (ctrls ++ f :: ws').Sublist (ctrls ++ f :: ws) :=
      ((List.take_sublist _ _).cons_cons f).append_left ctrls
    have hnd2 : (ctrls ++ f :: ws').Nodup := hnd.sublist hsub
    have hN2 : ∀ q ∈ ctrls ++ f :: ws', q < N := fun q hq => hN q (hsub.subset hq)
    have hφ1 : ∀ u : Fin (2 ^ N), (∃ w ∈ ws', qBit w u.val = 1) →
        applyCircuit N (zeroFlips cs f) ψ u = 0 := by
      rintro u ⟨w, hw, h1⟩
      have hw' : w ∈ ws := List.mem_of_mem_take hw
      rw [hzf, applyCircuit_xFlips hzs hfN]
      apply hψ
      refine ⟨w, hw', ?_⟩
      rw [qBit_flipAll hzsnd (hwN w hw'), ite_eq_right (hwnz w hw')]
      exact h1
    rw [applyCircuit_append, applyCircuit_append]
    have e1 := applyCircuit_xFlips hzs hfN
      (applyCircuit N (mcnotGates ctrls f ws') (applyCircuit N (zeroFlips cs f) ψ)) s
    rw [← hzf] at e1
    rw [e1, applyCircuit_mcnotGates hne hlen' hnd2 hN2 _ hφ1, hzf, applyCircuit_xFlips hzs hfN]
    congr 1
    -- the index identity
    have hcond : (∀ q ∈ ctrls, qBit q (flipAll N zs s).val = 1) ↔
        (∀ c ∈ cs, qBit c.1 s.val = bitOf c.2) := by
      constructor
      · intro h c hc
        have hcq : c.1 ∈ ctrls := List.mem_map_of_mem hc
        have h1 := h c.1 hcq
        rw [qBit_flipAll hzsnd (hctrlN _ hcq)] at h1
        by_cases hc2 : c.2 = false
        · rw [ite_eq_left ((mem_zeros_iff hndc hc).mpr hc2), fin2_add_one_eq_one] at h1
          rw [hc2]
          exact h1
        · rw [ite_eq_right (fun hm => hc2 ((mem_zeros_iff hndc hc).mp hm))] at h1
          have : c.2 = true := by simpa using hc2
          rw [this]
          exact h1
      · intro h q hq
        simp only [hctrls, List.mem_map] at hq
        obtain ⟨c, hc, rfl⟩ := hq
        rw [qBit_flipAll hzsnd (hctrlN _ (List.mem_map_of_mem hc))]
        have h1 := h c hc
        by_cases hc2 : c.2 = false
        · rw [ite_eq_left ((mem_zeros_iff hndc hc).mpr hc2), fin2_add_one_eq_one, h1, hc2]
          rfl
        · rw [ite_eq_right (fun hm => hc2 ((mem_zeros_iff hndc hc).mp hm)), h1]
          have : c.2 = true := by simpa using hc2
          rw [this]
          rfl
    have hinv : ∀ u : Fin (2 ^ N), flipAll N zs (flipAll N zs u) = u := by
      intro u
      apply fin_eq_of_qBit_eq
      intro k hk
      rw [qBit_flipAll hzsnd hk, qBit_flipAll hzsnd hk]
      split_ifs
      · exact fin2_add_one_add_one _
      · rfl
    unfold mcnotIndex pcIndex
    by_cases hc : ∀ c ∈ cs, qBit c.1 s.val = bitOf c.2
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
      apply fin_eq_of_qBit_eq
      intro k hk
      by_cases hkf : k = f
      · subst hkf
        rw [qBit_flipAll hzsnd hk, ite_eq_right hfz, qBit_flipBit_self hk, qBit_flipAll hzsnd hk,
          ite_eq_right hfz, qBit_flipBit_self hk]
      · rw [qBit_flipAll hzsnd hk, qBit_flipBit_of_ne hkf, qBit_flipAll hzsnd hk,
          qBit_flipBit_of_ne hkf]
        split_ifs
        · exact fin2_add_one_add_one _
        · rfl
    · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, hinv]

/-- **Well-formed pattern-controlled NOT.** Every gate is well-formed when the constraint qubits,
the target and the ancillas are distinct and in range and the spectator differs from the target. -/
theorem pcnotGates_wellFormed {N f spec : ℕ} {cs : List (ℕ × Bool)} {ws : List ℕ}
    (hnd : (cs.map Prod.fst ++ f :: ws).Nodup) (hN : ∀ q ∈ cs.map Prod.fst ++ f :: ws, q < N)
    (hspec : spec ≠ f) (hspecN : spec < N) :
    ∀ g ∈ pcnotGates cs f spec ws, QGateWellFormed N g := by
  have hfN : f < N := hN f (by simp)
  have hnd' := hnd
  rw [List.nodup_append] at hnd'
  obtain ⟨_, _, hdis⟩ := hnd'
  intro g hg
  unfold pcnotGates at hg
  split_ifs at hg with hcs
  · simp only [List.mem_singleton] at hg
    subst hg
    exact embeddedGate_wellFormed xGate xGate_unitary (Ne.symm hspec) hfN hspecN
  · have hflip : ∀ g ∈ zeroFlips cs f, QGateWellFormed N g := by
      intro g hg
      simp only [zeroFlips, List.mem_map] at hg
      obtain ⟨q, hq, rfl⟩ := hg
      have hqc : q ∈ cs.map Prod.fst := zeros_subset (List.mem_map.mpr hq)
      exact embeddedGate_wellFormed xGate xGate_unitary (hdis q hqc f List.mem_cons_self)
        (hN q (List.mem_append_left _ hqc)) hfN
    have hsub : (cs.map Prod.fst ++ f :: ws.take (cs.length - 2)).Sublist
        (cs.map Prod.fst ++ f :: ws) :=
      ((List.take_sublist _ _).cons_cons f).append_left _
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact hflip g hg
    · exact mcnotGates_wellFormed (hnd.sublist hsub) (fun q hq => hN q (hsub.subset hq)) g hg
    · exact hflip g hg

/-- **Linear size.** At most $12 k + 1$ gates for $k$ constraints. -/
theorem pcnotGates_length_le (cs : List (ℕ × Bool)) (f spec : ℕ) (ws : List ℕ) :
    (pcnotGates cs f spec ws).length ≤ 12 * cs.length + 1 := by
  unfold pcnotGates
  split_ifs
  · simp
  · have h1 : (zeroFlips cs f).length ≤ cs.length := by
      simp only [zeroFlips, List.length_map]
      exact List.length_filter_le _ _
    have h2 := mcnotGates_length_le (cs.map Prod.fst) f (ws.take (cs.length - 2))
    rw [List.length_map] at h2
    simp only [List.length_append]
    omega

/-- **Pattern-controlled NOT on a split index.** For a work-qubit target, the index part is kept and
the work part is flipped at $f$ when every constraint holds in that branch. -/
theorem pcIndex_joinIdx {m t f : ℕ} (hf : f < m) (cs : List (ℕ × Bool)) (r : Fin (2 ^ t))
    (w : Fin (2 ^ m)) :
    pcIndex (m + t) cs f (joinIdx r w) =
      joinIdx r (if ∀ c ∈ cs, splitBit r w c.1 = bitOf c.2 then flipBit m f w else w) := by
  unfold pcIndex
  simp only [qBit_joinIdx]
  split_ifs
  · exact flipBit_joinIdx hf r w
  · rfl

/-- **Pattern-controlled NOT on a branch state.** With work-qubit target and ancillas, and every
branch vanishing wherever an ancilla reads $1$, the gate list flips the target in exactly the
branches and work indices where every constraint holds. -/
theorem applyCircuit_pcnotGates_branchState {m t f spec : ℕ} {cs : List (ℕ × Bool)}
    {ws : List ℕ} (hnd : (cs.map Prod.fst ++ f :: ws).Nodup)
    (hN : ∀ q ∈ cs.map Prod.fst ++ f :: ws, q < m + t) (hws : cs.length - 2 ≤ ws.length)
    (hspec : spec ≠ f) (hspecN : spec < m + t) (hf : f < m) (hwsm : ∀ w ∈ ws, w < m)
    (α : Fin (2 ^ t) → ℂ) (ψ : Fin (2 ^ t) → (Fin (2 ^ m) → ℂ))
    (hψ : ∀ r (u : Fin (2 ^ m)), (∃ w ∈ ws, qBit w u.val = 1) → ψ r u = 0) :
    applyCircuit (m + t) (pcnotGates cs f spec ws) (branchState α ψ) =
      branchState α (fun r w =>
        ψ r (if ∀ c ∈ cs, splitBit r w c.1 = bitOf c.2 then flipBit m f w else w)) := by
  have h := funext (applyCircuit_pcnotGates hnd hN hws hspec hspecN (branchState α ψ)
    (branchState_eq_zero_of_clean hwsm α ψ hψ))
  rw [h]
  exact branchState_comp α ψ _ _ (fun r w => pcIndex_joinIdx hf cs r w)

end Cslib.Complexity.Classes.QMA.EnergyTest
