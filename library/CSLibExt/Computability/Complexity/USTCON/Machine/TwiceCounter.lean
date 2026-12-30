/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.SixSteps
import Mathlib.Tactic

/-! # The two-phase factor of the walk clock

For $N>0$ and more than $2N+1$ guard tests, either designated triple of distinct clock registers
repeats a verified body $2N+1$ times unless it halts early. The body must preserve the triple
and register 45 on normal exit; other protected registers retain their entry values.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

variable {x : List Bool}

private def counterIndex (n j : ℕ) := if j ≤ n then j else min (j-n) n
private def phaseCode (i p c : Reg) : Block := .branch (eqR i 3)
  (.branch (eqR p 0) (series [copy 1 p, copy 1 i]) (clear c)) (inc i)

private def ClockTriple (i p c : Reg) := (i = 38 ∧ p = 39 ∧ c = 40) ∨ (i = 41 ∧ p = 42 ∧ c = 43)

private def PhaseAt (i p c : Reg) (n j : ℕ) (s : Frame 48 x) :=
  s.reg i = counterIndex n j ∧ s.reg p = (if j ≤ n then 0 else 1) ∧
    s.reg c = (if j < 2*n+1 then 1 else 0)

private theorem phase_advance (r : ℕ → Bool) (F : ℕ) {i p c : Reg} (triple : ClockTriple i p c)
    {s : Frame 48 x} {w : Slot × ℕ} (rep : WalkRep s w) {j : ℕ}
    (h : PhaseAt i p c x.length j s) (hj : j < 2 * x.length + 1) (pos : 0 < x.length) :
    ∃ t, (phaseCode i p c).eval r F s = some (.ok t) ∧ PhaseAt i p c x.length (j+1) t ∧
      Preserves s t {i,p,c} := by
  let n := x.length
  have sep : p ≠ i ∧ i ≠ p ∧ i ≠ c ∧ c ≠ i ∧ c ≠ p ∧ p ≠ c ∧ (1 : Reg) ≠ p := by
    rcases triple with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  have z := rep.stable.cs.2.1
  have o := rep.stable.cs.2.2.1
  have en := rep.stable.len
  obtain ⟨idx, phase, running⟩ := h
  change s.reg i = counterIndex n j at idx
  change s.reg p = (if j ≤ n then 0 else 1) at phase
  change s.reg c = (if j < 2*n+1 then 1 else 0) at running
  have hold (a : Reg) (v : ℕ) (ha : a ∈ ({i,p,c} : Finset Reg)) : Preserves s (s.put a v) {i,p,c} :=
    ⟨rfl, rfl, fun l hl => Frame.put_reg_ne s (a := a) (b := l) (fun e => hl (e.symm ▸ ha)) v⟩
  by_cases mid : j = n
  · have ix : s.reg i = n := by simpa [counterIndex, mid, n] using idx
    have ph : s.reg p = 0 := by simpa [mid, n] using phase
    let t := (s.put p 1).put i 1
    refine ⟨t, ?_, ?_, ?_⟩
    · simp [phaseCode, Code.eval, eqR, tick, ix, en, ph, z, n, thenExit, series, copy, o,
        Frame.put, Function.update_of_ne, sep, t]
    · change j = x.length at mid
      simp [PhaseAt, t, Frame.put, Function.update_of_ne, sep, counterIndex, mid, running,
        Nat.min_eq_left pos, show x.length+1 < 2 * x.length + 1 by omega, n]
      omega
    · refine ⟨rfl, rfl, fun l hl => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [t, Frame.put, Function.update_of_ne, hl]
  · by_cases last : j = 2*n
    · have high : ¬j ≤ n := by omega
      have sub : j-n = n := by omega
      have ix : s.reg i = n := by simpa [counterIndex, high, sub] using idx
      have ph : s.reg p = 1 := by simpa [high] using phase
      refine ⟨s.put c 0, ?_, ?_, hold c 0 (by simp)⟩
      · simp [phaseCode, Code.eval, eqR, tick, ix, en, n, ph, z, clear, thenExit]
      · change PhaseAt i p c n (j+1) _
        simp [PhaseAt, Frame.put, Function.update_of_ne, sep, ix, ph, counterIndex,
          show ¬j+1 ≤ n by omega, show ¬j+1 < 2*n+1 by omega,
          Nat.min_eq_right (by omega : n ≤ j+1-n)]
    · have lo : counterIndex n j < n := by unfold counterIndex; split_ifs <;> omega
      have incIx : counterIndex n (j+1) = counterIndex n j + 1 := by
        unfold counterIndex; split_ifs <;> omega
      have hph : j+1 ≤ n ↔ j ≤ n := by omega
      have hrun : j+1 < 2*n+1 := by omega
      have eqn : s.reg i ≠ s.reg 3 := by rw [idx,en]; omega
      have incr : s.reg i + 1 < 2 ^ x.length.size := by
        rw [idx]; exact lt_of_le_of_lt lo (Nat.lt_size_self _)
      refine ⟨s.put i (s.reg i+1), ?_, ?_, hold i _ (by simp)⟩
      · rw [phaseCode, Code.eval]
        simp only [eqR, tick, eqn, ite_false, thenExit, Bool.false_eq_true]
        exact eval_inc r F _ _ incr
      · change PhaseAt i p c n (j+1) _
        change s.reg p = (if j ≤ n then 0 else 1) at phase
        simp only [PhaseAt, Frame.put_reg, Frame.put_reg_ne _ sep.1,
          Frame.put_reg_ne _ sep.2.2.2.1, idx, incIx, hph, phase, hrun, ite_true, true_and]
        simpa only [ite_eq_left (show j < 2*n+1 from hj)] using running

private theorem eval_loop (r : ℕ → Bool) (F : ℕ) (op : Op 48) (b : Block) (s : Frame 48 x) :
    (Code.loop (@op) b).eval r F s = whileEval (fun u => tick r u (op true false))
      (b.eval r F) F s := rfl

/-- **A two-phase clock wrapper executes exactly $2N+1$ body invocations.** The first phase
runs through indices zero to $N$ and the second through one to $N$. Early body verdicts
propagate. At normal exit all protected registers other than the three private counters retain
their values. -/
theorem sim_twice {r : ℕ → Bool} {F k : ℕ} {body : Block} {inner : Finset Reg} {i p c : Reg}
    (which : (i = 38 ∧ p = 39 ∧ c = 40) ∨ (i = 41 ∧ p = 42 ∧ c = 43))
    (ids : i ∈ inner ∧ p ∈ inner ∧ c ∈ inner ∧ (45 : Reg) ∈ inner)
    (sim : Simulates (x := x) r F body k inner) (pos : 0 < x.length) (hf : 2 * x.length + 1 < F) :
    Simulates (x := x) r F (twicePlusOne i p c body) ((2 * x.length + 1)*k) (inner \ {i,p,c}) := by
  intro s w rep six
  let n := x.length
  let D := 2*n+1
  let outer := inner \ {i,p,c}
  have disj : Disjoint ({i,p,c} : Finset Reg) (staticRegs ∪ {17,18,19,45}) := by
    rcases which with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  have writeKeep {u v : Frame 48 x} {w : Slot × ℕ} (h : WalkRep u w) (six : u.reg 45 = 6)
      (save : Preserves u v {i,p,c}) : WalkRep v w ∧ v.reg 45 = 6 ∧ Keeps u v outer := by
    have kept (a : Reg) (ha : a ∈ staticRegs ∪ {17,18,19,45}) :=
      save.2.2 a (disj.symm.notMem_of_mem_left_finset ha)
    exact ⟨⟨h.stable.of_agree save.1 (fun a ha => kept a (Finset.mem_union_left _ ha)),
      h.cur.of_agree (kept 17 (by decide)) (kept 18 (by decide)) (kept 19 (by decide)),
      save.2.1.trans h.off⟩, (kept 45 (by decide)).trans six,
      fun a ha => save.2.2 a (Finset.mem_sdiff.mp ha).2⟩
  let I := PhaseAt (x := x) i p c n
  have same {j s t} (h : I j s) (kt : Keeps s t inner) : I j t :=
    ⟨(kt _ ids.1).trans h.1, (kt _ ids.2.1).trans h.2.1, (kt _ ids.2.2.1).trans h.2.2⟩
  let u := ((s.put i 0).put p 0).put c 1
  have ke : Preserves s u {i,p,c} := by
    refine ⟨rfl, rfl, fun a h => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [u, Frame.put, Function.update_of_ne, h]
  obtain ⟨ru, su, protection⟩ := writeKeep rep six ke
  have uI : I 0 u := by
    rcases which with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [I, PhaseAt, u, counterIndex, Frame.put, Function.update_of_ne]
  have run := counted_loop r F D k body (phaseCode i p c) (eqR c 1) inner outer
    (Finset.sdiff_subset) ids.2.2.2 sim I (fun h k => same h k)
    (fun {j s w} h rep _ _ => by
      have g := h.2.2; have one := rep.stable.cs.2.2.1
      by_cases yes : j < D <;> simp [eqR, tick, g, one, D, yes] at *)
    (fun {j s w} h rep six lt => by
      obtain ⟨t, e, i', keep⟩ := phase_advance r F which rep h lt pos
      exact ⟨t, e, i', writeKeep rep six keep⟩) D 0 F u w ru su uI (by simp) hf
  have lifted := Agrees.pre protection run
  have one := rep.stable.cs.2.2.1
  rcases which with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simpa [twicePlusOne, series, Code.eval_seq, thenExit, u, Frame.put, Function.update_of_ne,
      one, phaseCode, eval_loop, outer, n, D] using lifted

end Cslib.Complexity.USTCON.Machine.Blocks
