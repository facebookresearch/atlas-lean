/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.ResidueFactors

open NumberField NumberField.RadicalTower Module

-- A single prime already forces a nonempty family of conjugate pairs.
example {K : Type} [Field K] [NumberField K] (c : 𝓞 K ≃+* 𝓞 K) (hc : Function.Involutive c)
    (i : 𝓞 K) (hi : i ^ 2 = -1) (hci : c i = -i) (hf : Fixed K 5 4) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ Ideal.comap c P ≠ P := by
  obtain ⟨S, hn, hs, _⟩ := residue_pairs c hc i hi hci {5} (by
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact ⟨by decide, by decide, ⟨2, by decide⟩, hf⟩)
  have hpos : 0 < finrank ℚ K := Module.finrank_pos
  rw [Finset.card_singleton, one_mul] at hn
  obtain ⟨P, hP⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨P, (hs P hP).1, fun he ↦ (hs P hP).2.2 (he.symm ▸ hP)⟩

#print axioms NumberField.RadicalTower.residue_pairs
