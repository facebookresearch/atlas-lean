/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.PiCalculus.Harmony.Scope
public import CSLibExt.Languages.PiCalculus.Harmony.Exposures

/-!
# Harmony for the finite π-calculus

The two semantics share the same locally nameless processes. In contrast with
the named agents of `PiCalculus.Late`, input and bound output here return a
body with index zero available for the bound name.
-/

public section

namespace Cslib.PiCalculus.Harmony

open SessionTypes.Endpoint

private theorem tau_of_step {p q : Proc} (h : Step p q) (hp : Core p) :
    ∃ r, Lab p .tau r ∧ Cong r q := by
  induction h with
  | commSelect h g =>
    obtain rfl := finiteLinear_select_eq h hp.1
    obtain rfl := finiteLinear_select_eq g hp.2
    exact ⟨_, .commL (.send _ _ _) (.recv _ _), .refl _⟩
  | parL _ ih =>
    obtain ⟨_, t, e⟩ := ih hp.1
    exact ⟨_, .left t _, .par_cong e (.refl _)⟩
  | parR _ ih =>
    obtain ⟨_, t, e⟩ := ih hp.2
    exact ⟨_, .right t _, .par_cong (.refl _) e⟩
  | nu _ ih =>
    obtain ⟨_, t, e⟩ := ih hp
    exact ⟨_, .hide t, .nu_cong e⟩
  | cong h _ g ih =>
    obtain ⟨_, t, e⟩ := ih ((finiteLinear_cong h).mp hp)
    obtain ⟨_, u, a⟩ := (sim_cong h hp).2 t
    exact ⟨_, u, a.symm.trans (e.trans g)⟩

/-- Harmony for processes without choice or replication, including open processes.
If `p` is in this fragment and congruent to `p'`, every late transition of `p'`
is matched by `p` with the same action and a congruent derivative. For any such
`p` and any `q`, a reduction from `p` to `q` is equivalent to an internal
transition from `p` to a process congruent to `q`. Input and bound output bind
index zero in the derivative. -/
theorem harmony :
    (∀ p p' : Proc, Core p → Cong p p' → ∀ l r, Lab p' l r → ∃ r', Lab p l r' ∧ Cong r' r) ∧
    ∀ p q : Proc, Core p → (Step p q ↔ ∃ r, Lab p .tau r ∧ Cong r q) := by
  constructor
  · intro p p' hp h l r t
    obtain ⟨s, u, e⟩ := (sim_cong h hp).2 t
    exact ⟨s, u, e.symm⟩
  · intro p q hp
    exact ⟨fun h => tau_of_step h hp, fun ⟨_, t, e⟩ => .cong (.refl _) (step_of_tau t) e⟩

end Cslib.PiCalculus.Harmony
