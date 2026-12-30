/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.SampleStep
import Mathlib.Tactic

/-! # Repeating a verified walk block with a finite controller

Suppose a guard recognizes the last index, the body preserves the protected counters on a normal
return, and advancing the index preserves the walk state. With more guard tests than iterations
remaining, the counted loop simulates their product with the body's step count, propagating any
earlier verdict.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

variable {x : List Bool}

/-- **Protected registers agree.** Every indicated register has its entry value at exit. -/
def Keeps (s u : Frame 48 x) (ids : Finset Reg) := ∀ i ∈ ids, u.reg i = s.reg i

/-- **Loop-controller writes preserve a walk boundary.** Writing a clock register outside the
static layout and three slot registers leaves the represented vertex and coin cursor unchanged. -/
theorem WalkRep.clockPut {s : Frame 48 x} {w : Slot × ℕ} (h : WalkRep s w) {i : Reg}
    (hi : i ∉ staticRegs ∪ {17,18,19}) (val : ℕ) : WalkRep (s.put i val) w := by
  have notS : i ∉ staticRegs := fun q => hi (Finset.mem_union_left _ q)
  have same (a : Reg) (hne : a ≠ i) : (s.put i val).reg a = s.reg a := Frame.put_reg_ne _ hne _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨h.stable.of_agree rfl (fun a ha => same a (fun e => notS (e ▸ ha))),
    h.cur.of_agree (same 17 (Ne.symm hi.2.1)) (same 18 (Ne.symm hi.2.2.1))
      (same 19 (Ne.symm hi.2.2.2)), h.off⟩

/-- **Prepending silent controller writes.** Preserving the protected registers before the
actual walk block preserves its outcome, including a halt. -/
theorem Agrees.pre {s u : Frame 48 x} {ids : Finset Reg} {m : Exit (Slot × ℕ)}
    {o : Option (Exit (Frame 48 x))} (h : Keeps s u ids) (a : Agrees u ids m o) :
    Agrees s ids m o := by
  cases m with
  | error => exact a
  | ok w =>
    obtain ⟨t, e, ht, k⟩ := a
    exact ⟨t, e, ht, fun i hi => (k _ hi).trans (h _ hi)⟩

/-- **A counting loop simulates repeated walk blocks.** Let the guard be true precisely
before index $D$. The body simulates $k$ steps and preserves enough controller registers to
advance the loop index. A normal advancement preserves the represented walk state. With more
than $D-j$ guard tests available from index $j$, the loop simulates $(D-j)k$ steps, stopping
immediately on a body verdict. -/
theorem counted_loop (r : ℕ → Bool) (F D k : ℕ) (body bump : Block) (guard : Op 48)
    (inner outer : Finset Reg) (sub : outer ⊆ inner) (six : (45 : Reg) ∈ inner)
    (sim : Simulates (x := x) r F body k inner) (I : ℕ → Frame 48 x → Prop)
    (same : ∀ {i s t}, I i s → Keeps s t inner → I i t)
    (test : ∀ {j s w}, I j s → WalkRep s w → s.reg 45 = 6 → j ≤ D →
      tick r s (guard true false) = some (.ok (decide (j < D), s)))
    (advance : ∀ {j s w}, I j s → WalkRep s w → s.reg 45 = 6 → j < D →
      ∃ u, bump.eval r F s = some (.ok u) ∧ I (j + 1) u ∧ WalkRep u w ∧ u.reg 45 = 6 ∧
        Keeps s u outer)
    (remaining j loops : ℕ) (s : Frame 48 x) (w : Slot × ℕ) (rep : WalkRep s w)
    (c6 : s.reg 45 = 6) (inv : I j s) (endp : j + remaining = D) (room : remaining < loops) :
    Agrees s outer ((logicalEdge x r)^[remaining*k] (.ok w))
      (whileEval (fun t => tick r t (guard true false)) ((Code.seq body bump).eval r F)
        loops s) := by
  induction remaining generalizing j s w loops with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : loops ≠ 0)
    have ht := test inv rep c6 (by omega)
    simp only [Nat.zero_mul, Function.iterate_zero_apply]
    refine ⟨s, ?_, rep, fun _ _ => rfl⟩
    simp [whileEval, ht, show ¬j < D by omega, thenExit]
  | succ n ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : loops ≠ 0)
    have tj : j < D := by omega
    have ht := test inv rep c6 tj.le
    simp only [Nat.succ_mul, Function.iterate_add_apply, whileEval, ht, tj, decide_true,
      ite_true, thenExit, Code.eval_seq]
    have out := sim s w rep c6
    cases he : (logicalEdge x r)^[k] (.ok w) with
    | error b =>
      rw [he] at out
      have terminal : (logicalEdge x r)^[n*k] (.error b) = .error b :=
        Function.iterate_fixed (f := logicalEdge x r) rfl _
      simp only [terminal]
      change body.eval r F s = some (.error b) at out
      rw [out]; rfl
    | ok w' =>
      rw [he] at out
      obtain ⟨t, et, rt, kt⟩ := out
      obtain ⟨u, eu, iu, ru, sixu, ku⟩ := advance (same inv kt) rt ((kt _ six).trans c6) tj
      have rest := ih (j + 1) l u w' ru sixu iu (by omega) (by omega)
      simp only [et, eu]
      exact Agrees.pre (fun a ha => (ku _ ha).trans (kt _ (sub ha))) rest

end Cslib.Complexity.USTCON.Machine.Blocks
