/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MultistationarityDegreeCriterionMultipleEquilibria

namespace DomainsTest.Biology.Biophysics.MultistationarityDegreeCriterionMultipleEquilibria

open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

variable {n ℓ d : ℕ} (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (c : Fin d → ℝ)
    (hdiss : G.Dissipative W)
    (hbd : ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0)
    (a : Fin n → ℝ) (ha : a ∈ posClassSet W c) (hfa : G.f a = 0)
    (hs : SignType.sign (G.M W piv a).det = (-1) ^ (G.N.rank + 1))

include hG hW hdiss hbd ha hfa hs

/-- If a pair contains all positive equilibria, both members are equilibria
and exactly one is nondegenerate. -/
example (b : Fin n → ℝ) (hpair : ∀ x ∈ posClassSet W c, G.f x = 0 → x = a ∨ x = b) :
    a ≠ b ∧ b ∈ posClassSet W c ∧ G.f b = 0 ∧
      (G.Nondegenerate a ↔ ¬G.Nondegenerate b) := by
  classical
  obtain ⟨⟨x, hx, y, hy, hxy, hfx, hfy⟩, ⟨z, hz, hfz, hnd⟩, hcount⟩ :=
    multiple_equilibria G hG W piv hW c ⟨a, ha⟩ hdiss hbd a ha hfa hs
  have hab : a ≠ b ∧ b ∈ posClassSet W c ∧ G.f b = 0 := by
    rcases hpair x hx hfx with rfl | rfl <;> rcases hpair y hy hfy with rfl | rfl <;> tauto
  refine ⟨hab.1, hab.2.1, hab.2.2, ?_⟩
  constructor
  · intro hna hnb
    obtain ⟨E, hE, hc, _⟩ := hcount fun x hx hfx =>
      (hpair x hx hfx).elim (fun h => h.symm ▸ hna) (fun h => h.symm ▸ hnb)
    have hsub : E ⊆ {a, b} := by
      intro x hx
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        hpair x ((hE _).mp hx).1 ((hE _).mp hx).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hab.1] at hle
    omega
  · intro hnb
    rcases hpair z hz hfz with he | he
    · exact he ▸ hnd
    · exact (hnb (he ▸ hnd)).elim

/-- Every finite list of distinct positive equilibria of even cardinality misses a positive
equilibrium if all positive equilibria are nondegenerate. -/
example (hnd : ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x)
    (S : Finset (Fin n → ℝ)) (hS : ∀ x ∈ S, x ∈ posClassSet W c ∧ G.f x = 0)
    (heven : Even S.card) : ∃ x ∈ posClassSet W c, x ∉ S ∧ G.f x = 0 := by
  classical
  obtain ⟨_, _, hcount⟩ :=
    multiple_equilibria G hG W piv hW c ⟨a, ha⟩ hdiss hbd a ha hfa hs
  obtain ⟨E, hE, _, hodd⟩ := hcount hnd
  have hsub : S ⊆ E := fun x hx => (hE x).mpr (hS x hx)
  have hne : ¬E ⊆ S := by
    intro h
    have heq := congrArg Finset.card (Finset.Subset.antisymm h hsub)
    obtain ⟨u, hu⟩ := heven
    obtain ⟨v, hv⟩ := hodd
    omega
  obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp hne
  exact ⟨x, ((hE x).mp hx).1, hxs, ((hE x).mp hx).2⟩

end DomainsTest.Biology.Biophysics.MultistationarityDegreeCriterionMultipleEquilibria
