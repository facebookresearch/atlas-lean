/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.CountedLoop
import Mathlib.Tactic

/-! # The radix-six part of the walk clock

On a well-formed input, if register 45 holds a representable six and the local fuel exceeds six
and is at least $N+3$, the inner clock simulates six port choices or returns the earlier visit
verdict. Only register 44 is removed from the protected clock set.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

variable {x : List Bool}

/-- **Mutable clock registers.** Only these nine registers are used to count iterations.
Register 45 is a separate read-only constant during the walk. -/
def mutableClock : Finset Reg := {36,37,38,39,40,41,42,43,44}

/-- **Writing a clock digit preserves the walk representation.** -/
theorem clock_write {s : Frame 48 x} {w : Slot × ℕ} (h : WalkRep s w) {i : Reg}
    (hi : i ∈ mutableClock) (n : ℕ) : WalkRep (s.put i n) w := h.clockPut
      ((by decide : Disjoint mutableClock (staticRegs ∪ {17,18,19})).notMem_of_mem_left_finset hi) n

/-- **A clock digit does not overwrite the six constant.** -/
theorem six_ne {i : Reg} (hi : i ∈ mutableClock) : (45 : Reg) ≠ i :=
  fun e => (by decide : (45 : Reg) ∉ mutableClock) (e.symm ▸ hi)

/-- **Six iterations of the edge transition.** Provided six is representable, the inner clock
performs six edge choices unless a visit accepts earlier. -/
theorem sim_sixSteps (r : ℕ → Bool) {F : ℕ} (hw : wellFormed x = true) (hf : x.length + 3 ≤ F)
    (cap : 6 < 2 ^ x.length.size) (fuel : 6 < F) :
    Simulates (x := x) r F sixSteps 6 (clockRegs.erase 44) := by
  intro s w rep c6
  let I (j : ℕ) (u : Frame 48 x) := u.reg 44 = j
  let outer := clockRegs.erase 44
  have same {i : ℕ} {u v : Frame 48 x} (h : I i u) (k : Keeps u v clockRegs) : I i v :=
    (k 44 (by decide)).trans h
  have test {j : ℕ} {u : Frame 48 x} {v : Slot × ℕ} (h : I j u) (_ : WalkRep u v)
      (six : u.reg 45 = 6) (_ : j ≤ 6) : tick r u (ltR 44 45 true false) =
        some (.ok (decide (j < 6),u)) := by
    change u.reg 44 = j at h
    simp [tick, ltR, h, six]
  have step {j : ℕ} {u : Frame 48 x} {v : Slot × ℕ} (h : I j u) (hu : WalkRep u v)
      (six : u.reg 45 = 6) (lt : j < 6) : ∃ t, (inc 44).eval r F u = some (.ok t) ∧
        I (j + 1) t ∧ WalkRep t v ∧ t.reg 45 = 6 ∧ Keeps u t outer := by
    change u.reg 44 = j at h
    refine ⟨u.put 44 (j + 1), ?_, Frame.put_reg .., clock_write hu (by decide) _, ?_, ?_⟩
    · rw [eval_inc r F u 44 (by omega), h]
    · simpa [Frame.put, Function.update_of_ne] using six
    · exact fun a ha => Frame.put_reg_ne _ (Finset.mem_erase.mp ha).1 _
  have ini := clock_write rep (i := 44) (by decide) 0
  have run := counted_loop r F 6 1 walkStep (inc 44) (ltR 44 45) clockRegs outer
    (Finset.erase_subset ..) (by decide) (sim_walkStep r hw hf) I (fun h k => same h k)
    (fun h rep c6 le => test h rep c6 le) (fun h rep c6 lt => step h rep c6 lt)
    6 0 F (s.put 44 0) w ini (by simpa [Frame.put, Function.update_of_ne] using c6)
    (Frame.put_reg ..) (by decide) fuel
  simp only [Nat.mul_one] at run
  have save : Keeps s (s.put 44 0) outer :=
    fun a ha => Frame.put_reg_ne _ (Finset.mem_erase.mp ha).1 _
  exact Agrees.pre save run

end Cslib.Complexity.USTCON.Machine.Blocks
