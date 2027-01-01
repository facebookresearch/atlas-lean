/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Cuts

namespace MathlibExt.GroupTheory.WordCompression

private def z (b : Bool) : Word ℕ :=
  if b then [(3, true), (3, true), (4, true), (5, false)] else [(6, false)]

example : ∃ (e : Ends ℕ Bool) (x : Index Bool → ℕ) (m : Bool → Word ℕ),
    (∀ i, (m i).length ≤ 3) ∧ ∀ s : Side (ℕ × Bool) Bool,
      interpret id ((runPacking ℕ).pack ∘ m) (mapSide (packRuns x) (e.pop s)) =
        (runPacking ℕ).pack (interpret id z s) := by
  obtain ⟨e, x, m, hx, hp, he, h, hl, hr⟩ := popRuns z (k := 3)
    (by intro i; cases i <;> decide)
    (by intro i; cases i <;> simp [z, FreeGroup.IsReduced, List.isChain_cons_cons])
  refine ⟨e, x, m, hl, fun s => ?_⟩
  rw [forwardRuns e x hx hp m h hr, he]

example (key : Word ℕ → ℕ) (hk : Function.Injective key) :
    ∃ (e : Ends ℕ Bool) (m : Bool → Word ℕ),
      e.wrap (fun _ => 1) m = z ∧ (pairPacking (fun _ => true) key hk).Exposed e (fun _ => 1) m := by
  obtain ⟨e, m, he, hp, _, _⟩ := popPairs (fun _ => true) key hk z (k := 4)
    (by intro i; cases i <;> decide)
    (by intro i; cases i <;> simp [z, FreeGroup.IsReduced, List.isChain_cons_cons])
  exact ⟨e, m, he, hp⟩

end MathlibExt.GroupTheory.WordCompression
