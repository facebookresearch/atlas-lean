/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.Basic.Sign.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Sign

/-!
# Full support of flux topes

We use the steady-state cone `WantedExt.Biology.ElementaryModesWanted.fluxCone`. Its closure
under addition and nonnegative scaling lets us perturb a flux by a small positive multiple of
another flux. Finiteness of the reaction set gives one perturbation size that preserves every
nonzero sign at once.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.FluxTopes

open WantedExt.Biology.ElementaryModesWanted SignType Filter Topology

variable {M R : Type*} [Fintype R] {N : Matrix M R ℝ} {irrev : Set R}

/-- A flux cone is consistent if each reaction admits a positive steady-state flux through it,
and each reaction outside the irreversible set also admits a negative one. The witnesses can
differ between reactions and directions.

Source: [M. P. Gerstl, S. Müller, G. Regensburger and J. Zanghellini, *Flux tope analysis:
studying the coordination of reaction directions in metabolic networks* (§2.4)
(not read; unverified)][gerstl2019flux]. -/
def IsConsistent (N : Matrix M R ℝ) (irrev : Set R) : Prop :=
  ∀ i, (∃ v ∈ fluxCone N irrev, 0 < v i) ∧ (i ∉ irrev → ∃ v ∈ fluxCone N irrev, v i < 0)

/-- A sign vector indexing a flux tope is realised in the cone and maximal among realised
sign vectors. Here a larger vector may fill zeros but must agree at all nonzero coordinates:
the two nonzero signs are incomparable, unlike in the linear order on `SignType`.

Source: [M. P. Gerstl, S. Müller, G. Regensburger and J. Zanghellini, *Flux tope analysis:
studying the coordination of reaction directions in metabolic networks* (§2.3)
(not read; unverified)][gerstl2019flux]. -/
def IsFluxTopeSign (N : Matrix M R ℝ) (irrev : Set R) (τ : R → SignType) : Prop :=
  (∃ v ∈ fluxCone N irrev, sign ∘ v = τ) ∧
    ∀ w ∈ fluxCone N irrev, (∀ i, τ i ≠ 0 → sign (w i) = τ i) → sign ∘ w = τ

/-- Fill a finite set of coordinates while keeping the directions already used by `v`. -/
private theorem extend_support (h : IsConsistent N irrev) {v : R → ℝ} (hv : v ∈ fluxCone N irrev)
    (s : Finset R) : ∃ u ∈ fluxCone N irrev, (∀ i ∈ s, u i ≠ 0) ∧
      ∀ i, v i ≠ 0 → sign (u i) = sign (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v, hv, by simp, fun _ _ => rfl⟩
  | @insert j s _ ih =>
    obtain ⟨u, hu, hs, he⟩ := ih
    by_cases hj : u j = 0
    · obtain ⟨w, hw, hwj⟩ := (h j).1
      have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, u i ≠ 0 →
          sign ((u + t • w) i) = sign (u i) := by
        refine eventually_all.mpr fun i => ?_
        by_cases hi : u i = 0
        · simp [hi]
        have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have ht : Tendsto (fun t : ℝ => u i + t * w i) (𝓝[>] 0) (𝓝 (u i)) := by
          simpa using (tendsto_const_nhds (x := u i)).add (hid.mul_const (w i))
        have hlim := (continuousAt_sign_of_ne_zero hi).tendsto.comp ht
        rw [nhds_discrete SignType, tendsto_pure] at hlim
        exact hlim.mono fun _ ht' _ => ht'
      have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hkeep⟩ := (hpos.and hsign).exists
      refine ⟨u + t • w, (fluxCone N irrev).add_mem hu ((fluxCone N irrev).smul_mem ht.le hw),
        ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj, zero_add] using
            (mul_pos ht hwj).ne'
        · exact sign_ne_zero.mp ((hkeep i (hs i hi)).symm ▸ sign_ne_zero.mpr (hs i hi))
      · intro i hi
        have hui : u i ≠ 0 := sign_ne_zero.mp (by rw [he i hi]; exact sign_ne_zero.mpr hi)
        exact (hkeep i hui).trans (he i hi)
    · exact ⟨u, hu, (Finset.forall_mem_insert _ _ _).mpr ⟨hj, hs⟩, he⟩

/-- For a consistent flux cone, each reaction runs forward in some full-support flux and
each reversible reaction also runs backward in some full-support flux. Moreover, every
maximal realised sign vector (the sign vector of a flux tope) has no zero coordinate.

Source: [M. P. Gerstl, S. Müller, G. Regensburger and J. Zanghellini, *Flux tope analysis:
studying the coordination of reaction directions in metabolic networks* (§2.4, Propositions 1
and 2) (not read; unverified)][gerstl2019flux]. -/
theorem IsConsistent.full_support (h : IsConsistent N irrev) :
    (∀ i, (∃ v ∈ fluxCone N irrev, 0 < v i ∧ ∀ j, v j ≠ 0) ∧
      (i ∉ irrev → ∃ v ∈ fluxCone N irrev, v i < 0 ∧ ∀ j, v j ≠ 0)) ∧
    ∀ τ, IsFluxTopeSign N irrev τ → ∀ i, τ i ≠ 0 := by
  constructor
  · intro i
    constructor
    · obtain ⟨v, hv, hi⟩ := (h i).1
      obtain ⟨u, hu, hs, he⟩ := extend_support h hv Finset.univ
      exact ⟨u, hu, sign_eq_one_iff.mp ((he i hi.ne').trans (sign_pos hi)),
        fun j => hs j (Finset.mem_univ j)⟩
    · intro hrev
      obtain ⟨v, hv, hi⟩ := (h i).2 hrev
      obtain ⟨u, hu, hs, he⟩ := extend_support h hv Finset.univ
      exact ⟨u, hu, sign_eq_neg_one_iff.mp ((he i hi.ne).trans (sign_neg hi)),
        fun j => hs j (Finset.mem_univ j)⟩
  · rintro τ ⟨⟨v, hv, rfl⟩, hmax⟩ i
    obtain ⟨u, hu, hs, he⟩ := extend_support h hv Finset.univ
    rw [← hmax u hu (fun j hj => he j (sign_ne_zero.mp hj))]
    exact sign_ne_zero.mpr (hs i (Finset.mem_univ i))

end Domains.Biology.Dynamics.FluxTopes
