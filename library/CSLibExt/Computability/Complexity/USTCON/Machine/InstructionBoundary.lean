/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Frame
public import CSLibExt.Computability.Complexity.USTCON.Machine.ForcedPhase
public import CSLibExt.Computability.Complexity.RegisterMachine.DeterministicInstructions
import Mathlib.Tactic

/-! # Timed instruction boundaries for the concrete binary table

At a ready instruction boundary, register values, input position and logical coin cursor
describe the concrete configuration. A bound on reachable cores bounds the physical transitions
for clear, copy, increment and the two comparisons, including their choice of exit; these
operations consume no coins.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

variable {R : ℕ} {L : Type} {x : List Bool}
local notation "RC" => Cfg R Bool (CompState R L) x

/-- **Representation at a register instruction boundary.** The raw compiler can reach the
configuration, its control is at the specified instruction, the input head agrees with the
frame, and all physical tapes hold precisely the finite-width values reported by the frame. -/
structure AtFrame (hR : 0 < R) (P : RegProg R L) (q : L) (s : Frame R x) (c : RC) : Prop where
  /-- **The raw compiler can reach this configuration.** -/
  accessible : Accessible hR P c
  /-- **Control is at the executable label.** -/
  state : c.state = some (.exec q)
  /-- **The shifted input-head position agrees with the frame.** -/
  head : c.inputPos = s.pos
  /-- **Every register value is representable and encoded on its ready tape.** -/
  data : ∃ a : Fin R → Fin (2 ^ x.length.size), (∀ i, (a i).val = s.reg i) ∧ ReadyCfg a c

/-- **Representing an instruction exit.** A Boolean halt has written exactly its verdict.
A normal exit represents the successor label and frame, including its logical coin cursor. -/
def AtExit (hR : 0 < R) (P : RegProg R L) : Exit (L × Frame R x) → RC × ℕ → Prop
  | .error b, (c, _) => c.Halted ∧ c.output = [b]
  | .ok (q, s), (c, off) => AtFrame hR P q s c ∧ off = s.used

/-- **A deterministic ready-to-ready phase implements a frame update.** A forced path of
any finite length with the indicated new register values and input head realizes its normal
exit within the bound on reachable cores. No logical coin is consumed. -/
theorem lift_ready_phase (hR : 0 < R) (P : RegProg R L) (r : ℕ → Bool) {s u : Frame R x}
    {q q' : L} {c d : RC} {j B : ℕ} (hs : AtFrame hR P q s c)
    (hc : (Set.range fun p : (compile hR P).ComputationPath x => p.last.core).encard ≤ (B : ℕ∞))
    (path : DetPath (compile hR P) x j c d) (hq : d.state = some (.exec q'))
    (hp : d.inputPos = u.pos) (hu : u.used = s.used) (a : Fin R → Fin (2 ^ x.length.size))
    (ha : ∀ i, (a i).val = u.reg i) (hr : ReadyCfg a d) :
    ∃ t ≤ B, AtExit hR P (.ok (q', u)) ((machineStep hR P r)^[t] (c, s.used)) := by
  have hn : ¬ d.Halted := by simp [Cfg.Halted, hq]
  obtain ⟨t, ht, eq⟩ := forced_phase_bound hR P hs.accessible path hn hr.2 hc
  refine ⟨t, ht, ?_⟩
  rw [eq]
  exact ⟨⟨hs.accessible.after_forced hR P path hn hr.2, hq, hp, a, ha, hr⟩, hu.symm⟩

private theorem val_update (s : Frame R x) (a : Fin R → Fin (2 ^ x.length.size))
    (h : ∀ i, (a i).val = s.reg i) (i : Fin R) (v : Fin (2 ^ x.length.size)) (j : Fin R) :
    (Function.update a i v j).val = (s.put i v.val).reg j := by
  by_cases he : j = i
  · subst j; simp [Frame.put]
  · simp [Frame.put, Function.update_of_ne he, h]

/-- **Cost of a compiled register arithmetic or comparison instruction.** A clear, copy,
increment, equality test or unsigned order test with a ready input reaches precisely the exit
of the instruction evaluator within the reachable-core bound, with its logical cursor intact. -/
theorem arithmetic_tick (hR : 0 < R) (P : RegProg R L) (r : ℕ → Bool) {s : Frame R x}
    {q : L} {c : RC} {B : ℕ} (hs : AtFrame hR P q s c)
    (hc : (Set.range fun p : (compile hR P).ComputationPath x => p.last.core).encard ≤ (B : ℕ∞))
    (op : match P.inst q with
      | .zero .. | .inc .. | .copy .. | .eq .. | .lt .. => True | _ => False) :
    ∃ z, tick r s (P.inst q) = some z ∧
      ∃ t ≤ B, AtExit hR P z ((machineStep hR P r)^[t] (c, s.used)) := by
  obtain ⟨a, ha, hr⟩ := hs.data
  cases hi : P.inst q <;> simp only [hi] at op
  case zero i next =>
    obtain ⟨j, d, _, path, hq, hp, hd⟩ := detPath_zero hR P q next i hi a c hs.state hr
    refine ⟨_, rfl, lift_ready_phase hR P r hs hc path hq (hp.trans hs.head) rfl _ ?_ hd⟩
    exact val_update s a ha i 0
  case copy i k next =>
    obtain ⟨j, d, _, path, hq, hp, hd⟩ := detPath_copy hR P q next i k hi a c hs.state hr
    refine ⟨_, rfl, lift_ready_phase hR P r hs hc path hq (hp.trans hs.head) rfl _ ?_ hd⟩
    simpa only [ha] using val_update s a ha k (a i)
  case inc i yes no =>
    obtain ⟨j, d, _, path, hq, hp, hd⟩ := detPath_inc hR P q yes no i hi a c hs.state hr
    by_cases ok : (a i).val + 1 < 2 ^ x.length.size
    · have h := ok; rw [ha] at h
      simp only [ok, dite_true, ite_true] at hq hd
      simp only [tick, h, ite_true, Option.some.injEq, exists_eq_left']
      apply lift_ready_phase hR P r (u := s.put i (s.reg i + 1)) hs hc path hq
        (hp.trans hs.head) rfl _ _ hd
      simpa only [ha] using val_update s a ha i ⟨(a i).val + 1, ok⟩
    · have h := ok; rw [ha] at h
      simp only [ok, dite_false, ite_false] at hq hd
      simp only [tick, h, ite_false, Option.some.injEq, exists_eq_left']
      exact lift_ready_phase hR P r hs hc path hq (hp.trans hs.head) rfl _
        (val_update s a ha i 0) hd
  case eq i k yes no =>
    obtain ⟨j, d, _, path, hq, hp, hd⟩ := detPath_eq hR P q yes no i k hi a c hs.state hr
    have h : a i = a k ↔ s.reg i = s.reg k := by simp only [Fin.ext_iff, ha]
    simp only [h] at hq
    exact ⟨_, rfl, lift_ready_phase hR P r hs hc path hq (hp.trans hs.head) rfl _ ha hd⟩
  case lt i k yes no =>
    obtain ⟨j, d, _, path, hq, hp, hd⟩ := detPath_lt hR P q yes no i k hi a c hs.state hr
    simp only [ha] at hq
    exact ⟨_, rfl, lift_ready_phase hR P r hs hc path hq (hp.trans hs.head) rfl _ ha hd⟩

end Cslib.Complexity.USTCON.Machine
