/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.LowEventKnowledge

/-! # Monotonicity of attacker knowledge -/

namespace Cslib.Security.InformationFlow.LowEventKnowledge

private theorem emits_before_event {Γ : Nat → Bool} {start finish : Configuration}
    {trace : List (LowEvent Γ)} {event : LowEvent Γ}
    (run : Emits Γ start (trace ++ [event]) finish) : ∃ mid, Emits Γ start trace mid := by
  unfold Emits at run
  generalize hs : (finish, trace ++ [event]) = s at run
  have htrace : s.2 = trace ++ [event] := congrArg Prod.snd hs.symm
  clear hs
  induction run with
  | refl => simp at htrace
  | @tail prev next run step ih =>
    obtain ⟨label, _, hlabel⟩ := step
    rw [hlabel] at htrace
    cases label with
    | none => exact ih (by simpa using htrace)
    | some e =>
      have heq : prev.2 = trace := List.append_inj_left' htrace rfl
      rw [← heq]
      exact ⟨prev.1, run⟩

/-- **Monotonicity of attacker knowledge.** Fix a two-level policy `Γ`, a command `c` and
an initial low projection represented by `low₀`. For a trace in the terminating low-event
language and `1 ≤ i ≤ trace.length`, every initial memory in the termination-insensitive
knowledge set after `i` events is also in that set after `i - 1` events. This includes the
empty prefix and the final termination event. The language hypothesis specifies the domain
of the proposition; the inclusion itself holds even for arbitrary traces.

Source: A. Askarov and A. Sabelfeld, "Gradual release: unifying declassification, encryption
and key release policies", *Proceedings of the 2007 IEEE Symposium on Security and Privacy*,
Section 2, Proposition 1 (monotonicity of knowledge). -/
public theorem knowledge_prefix_antitone (Γ : Nat → Bool) (c : Command) (low₀ : Memory)
    (trace : List (LowEvent Γ)) (_htrace : trace ∈ (attackerKnowledge Γ).language c low₀)
    (i : Nat) (hi : 1 ≤ i) (hle : i ≤ trace.length) :
    (attackerKnowledge Γ).terminationInsensitive c low₀ (trace.take i) ⊆
      (attackerKnowledge Γ).terminationInsensitive c low₀ (trace.take (i - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [Nat.succ_sub_one, List.take_succ_eq_append_getElem hle]
  simp only [(attackerKnowledge Γ).terminationInsensitive_eq, (attackerKnowledge Γ).raw_eq]
  rintro memory ⟨⟨hlow, hrun⟩, hinit⟩
  refine ⟨⟨hlow, ?_⟩, hinit⟩
  have hprefix : ∃ mid, Emits Γ (.running memory c) (trace.take j) mid := by
    rcases hrun with ⟨_, _, h⟩ | ⟨_, h⟩ <;> exact emits_before_event h
  obtain ⟨_ | _, h⟩ := hprefix
  · exact Or.inl ⟨_, _, h⟩
  · exact Or.inr ⟨_, h⟩

end Cslib.Security.InformationFlow.LowEventKnowledge
