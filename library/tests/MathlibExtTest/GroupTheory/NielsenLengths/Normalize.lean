/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NielsenLengths.Normalize

/-!
# Fixed points and normalization

In rank one every move is trivial, so the normalization conditions permit
the zero cocycle. In rank two the unit condition rules it out.
-/

namespace MathlibExt.NielsenLengths

private noncomputable def trivialAction (n : ℕ) : Displacement (MulAut (FreeGroup (Fin n))) ℝ where
  act := 1
  vec _ := 0
  mul _ _ := by simp

example : Normalized (trivialAction 1) :=
  ⟨fun _ _ => rfl, fun _ _ ne => False.elim (ne (Subsingleton.elim _ _)), by simp [trivialAction]⟩

example : ¬ Normalized (trivialAction 2) := by
  intro h
  have e := h.unit (0, true) (1, false) (by decide)
  simp [trivialAction] at e

example : ∃ (g : MulAut (FreeGroup (Fin 3))) (p : Fin 3 → Fin 3 × Bool),
    Signed g ∧ g * move (0, true) (2, false) =
      move (relabel p (0, true)) (relabel p (2, false)) * g ∧
    relabel p (0, true) = (1, false) := by
  obtain ⟨g,p,hg,inj,h,eq⟩ := match_letters (fun _ : Unit => ((0 : Fin 3), true))
    (fun _ => (1, false)) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  exact ⟨g, p, hg, transport _ _ inj h _ _, eq ()⟩

end MathlibExt.NielsenLengths
