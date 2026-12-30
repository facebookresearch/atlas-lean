/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.TwiceCounter
import Mathlib.Tactic

/-! # The full mixed-radix walk clock

For a well-formed input of positive length $N$, assume six fits in a register, register 45
contains six, and the local loop budget $2N+4$ exceeds six. From a represented walk state the
nested counters simulate $3(2N+1)^2(2N+2)$ logical steps or propagate an earlier verdict; no
single register stores the horizon.
-/

public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

variable {x : List Bool}

/-- **Correct duration of the mixed-radix port walk.** On a well-formed input of positive
length $N$ with six representable, a normal clock expiry uses exactly the walk horizon in
logical steps; an earlier verdict is that of those same steps. The actual counters remain
single-width registers even though the product need not fit one register. -/
theorem sim_clockedWalk (r : ℕ → Bool) (hw : wellFormed x = true) (hn : 0 < x.length)
    (cap : 6 < 2 ^ x.length.size) (fuel : 6 < 2 * x.length + 4) :
    Simulates (x := x) r (2 * x.length + 4) clockedWalk (walkHorizon x.length) ∅ := by
  let n := x.length
  let F := 2*n + 4
  let K := 2*n + 1
  let inner := twicePlusOne 41 42 43 sixSteps
  let mid := twicePlusOne 38 39 40 inner
  let regs₀ := clockRegs.erase 44
  let regs₁ := regs₀ \ {41,42,43}
  let regs₂ := regs₁ \ {38,39,40}
  have hf : K < F := by dsimp [K,F]; omega
  have init := sim_sixSteps r (F := F) hw (by dsimp [F,n]; omega) cap fuel
  have a : Simulates (x := x) r F inner (K*6) regs₁ :=
    sim_twice (Or.inr ⟨rfl,rfl,rfl⟩) (by decide) init hn hf
  have b : Simulates (x := x) r F mid (K*(K*6)) regs₂ :=
    sim_twice (Or.inl ⟨rfl,rfl,rfl⟩) (by decide) a hn hf
  intro s w rep six
  let I (j : ℕ) (u : Frame 48 x) := u.reg 36 = min j n ∧ u.reg 37 = if j < n+1 then 1 else 0
  let update := Code.branch (eqR 36 3) (clear 37) (inc 36)
  have same {i : ℕ} {u v : Frame 48 x} (h : I i u) (k : Keeps u v regs₂) : I i v :=
    ⟨(k 36 (by decide)).trans h.1, (k 37 (by decide)).trans h.2⟩
  have test {i : ℕ} {u : Frame 48 x} {w' : Slot × ℕ} (h : I i u) (p : WalkRep u w')
      (_ : u.reg 45 = 6) (_ : i ≤ n+1) : tick r u (eqR 37 1 true false) =
        some (.ok (decide (i < n+1),u)) := by
    by_cases he : i < n+1 <;> simp [tick, eqR, h.2, p.stable.cs.2.2.1, he]
  have advance {i : ℕ} {u : Frame 48 x} {w' : Slot × ℕ} (h : I i u) (p : WalkRep u w')
      (su : u.reg 45 = 6) (lt : i < n+1) : ∃ v, update.eval r F u = some (.ok v) ∧
        I (i+1) v ∧ WalkRep v w' ∧ v.reg 45 = 6 ∧ Keeps u v ∅ := by
    have i0 := h.1.trans (Nat.min_eq_left (by omega))
    have en : u.reg 3 = n := p.stable.len
    by_cases last : i = n
    · refine ⟨u.put 37 0, ?_, ?_, clock_write p (by decide) _, ?_, by simp [Keeps]⟩
      · simp [update, Code.eval, tick, eqR, i0, en, last, clear, thenExit]
      · simp [I, last, Frame.put, Function.update_of_ne, i0]
      · simpa [Frame.put, Function.update_of_ne] using su
    · have hp : i+1 ≤ n := by omega
      have vcap : u.reg 36 + 1 < 2 ^ x.length.size := (i0 ▸ hp).trans_lt (Nat.lt_size_self _)
      refine ⟨u.put 36 (u.reg 36 + 1), ?_, ?_, clock_write p (by decide) _, ?_, by simp [Keeps]⟩
      · rw [show update = Code.branch (eqR 36 3) (clear 37) (inc 36) by rfl, Code.eval]
        simp only [tick, eqR, i0, en, last, ite_false, thenExit, Bool.false_eq_true]
        simpa only [i0] using eval_inc r F u 36 vcap
      · simp [I, Frame.put, Function.update_of_ne, i0, h.2, lt,
          show i < n by omega]
      · simpa [Frame.put, Function.update_of_ne] using su
  let u := (s.put 36 0).put 37 1
  have ru : WalkRep u w := clock_write (clock_write rep (i := 36) (by decide) 0) (by decide) 1
  have run := counted_loop r F (n+1) (K*(K*6)) mid update (eqR 37 1) regs₂ ∅ (by simp)
    (by decide) b I (fun h k => same h k) (fun h p s l => test h p s l)
    (fun h p s l => advance h p s l) (n+1) 0 F u w ru (by
      simpa [u, Frame.put, Function.update_of_ne] using six)
    (by simp [I, u, Frame.put, Function.update_of_ne]) (by omega) (by dsimp [F]; omega)
  have result := Agrees.pre (s := s) (by simp [Keeps]) run
  have horizon : walkHorizon n = (n+1) * (K * (K*6)) := by unfold walkHorizon K; ring
  change Agrees s ∅ ((logicalEdge x r)^[walkHorizon n] (.ok w)) (clockedWalk.eval r F s)
  rw [horizon]
  change Agrees s ∅ _
    ((series [clear 36, copy 1 37, .loop (eqR 37 1) (.seq mid update)]).eval r F s)
  simp only [series, Code.eval_seq, eval_clear, eval_copy, thenExit]
  have one : (s.put 36 0).reg 1 = 1 := by simpa [Frame.put, Function.update_of_ne] using
    rep.stable.cs.2.2.1
  rw [one]; exact result

end Cslib.Complexity.USTCON.Machine.Blocks
