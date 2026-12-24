/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.HierarchicalPiTerms

/-!
# Uniform depth bounds along reductions
-/

namespace Cslib.PiCalculus.Annotated

open Relation

-- The same bound works for every continuation of every reachable state.
example {P : Term} (h : Hierarchical P) :
    ∃ k, ∀ Q R : Term, ReflTransGen Reduces P Q → ReflTransGen Reduces Q R →
      Q.depth ≤ k ∧ R.depth ≤ k := by
  obtain ⟨k, bound⟩ := h.depthBounded
  exact ⟨k, fun Q R hQ hR => ⟨bound Q hQ, bound R (hQ.trans hR)⟩⟩

-- A silent step activates a private channel, then communication transmits it.
private def sender : Term := .choice (.prefix (.out (.var 0) (.var 0)) .nil)

private def receiver : Term :=
  .choice (.prefix (.inp (.var 0)) (.choice (.prefix (.out (.var 0) (.var 1)) .nil)))

private def active : Term := .nu () (.par sender receiver)

private def start : Term := .choice (.prefix .tau active)

example (h : Hierarchical start) :
    ∃ k, start.depth ≤ k ∧ active.depth ≤ k ∧ Term.depth (.nu () (.par .nil sender)) ≤ k := by
  have fire : Reduces start active :=
    .tau (.nu () () (.par (.choice _) (.choice _)))
  have send : Reduces active (.nu () (.par .nil sender)) := by
    apply Reduces.nu
    exact Reduces.comm (.prefix _ .nil)
      (.prefix _ (.choice (.prefix (.out (.var 0) (.var 1)) .nil))) .nil (.choice _)
  obtain ⟨k, bound⟩ := h.depthBounded
  exact ⟨k, bound _ .refl, bound _ (.single fire), bound _ (.tail (.single fire) send)⟩

end Cslib.PiCalculus.Annotated
