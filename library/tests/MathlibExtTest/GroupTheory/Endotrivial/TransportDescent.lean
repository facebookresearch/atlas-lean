/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.TransportDescent

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

variable {G k : Type} [Group G] [Finite G] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

-- With R = S Sylow in G, the extension agrees on the intersection of
-- the normalizers, even without a global character.
example (S : Sylow p G) (P : Subgroup G) (hp : P ≠ ⊥) (hlt : P < S)
    (hn : (S : Subgroup G) ≤ Subgroup.normalizer P)
    (hs : ∀ L ≤ Subgroup.normalizer P, IsPGroup p L → ∃ t ∈ Subgroup.normalizer P,
      L.map (MulAut.conj t).toMonoidHom ≤ (S : Subgroup G))
    (w : G → kˣ) (hm : Endotrivial.TransportLaw (S : Subgroup G) (Nat.card P) w)
    (hk : ∀ a ∈ rhoInfty p (S : Subgroup G), w a = 1) :
    ∃ f : G → kˣ, (∀ a ∈ ⨆ i, rho p (S : Subgroup G) i P, f a = 1) ∧
      ∀ a ∈ Subgroup.normalizer P ⊓ Subgroup.normalizer S, f a = w a := by
  obtain ⟨f, _, _, hf, he⟩ := extend_normalizer hp hlt le_rfl hn S.isPGroup hs w hm hk
  exact ⟨f, hf, fun a ha => he _ le_rfl hlt a ha.1
    (Subgroup.conjAct_pointwise_smul_iff.mpr ha.2).le⟩

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
