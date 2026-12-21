/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.CospanTrackTransport
import Mathlib.Tactic

noncomputable section

open CospanTracks CategoryTheory TopCat ContinuousMap

-- An inverse homotopy gives an actual path inside the fiber over the given endpoint.
example {A B : TopCat} {f g : A ⟶ B} (h : f.hom.Homotopy g.hom) :
    ∃ (F : C(homotopyPullback f (𝟙 B), homotopyPullback g (𝟙 B)))
      (G : C(homotopyPullback g (𝟙 B), homotopyPullback f (𝟙 B))), ∀ z,
      ∃ p : Path (G (F z)) z, ∀ s, homotopyPullbackRight f (𝟙 B) (p s) =
        homotopyPullbackRight f (𝟙 B) z := by
  obtain ⟨F, G, _, _, ⟨H⟩, _⟩ := mapping_path h
  exact ⟨F, G, fun z ↦ ⟨H.toHomotopy.evalAt z, fun s ↦ H.prop s z⟩⟩

example {X Y B : TopCat} (f : X ⟶ B) (g : Y ⟶ B) (z : homotopyPullback f g)
    (t : unitInterval) : stored f g z t = homotopyPullbackPath f g z (TopCat.I.homeomorph.symm t) :=
  stored_apply ..

end
