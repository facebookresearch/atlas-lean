/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# Testing a central series by commutators

An ascending chain `1 = A 0 ≤ A 1 ≤ ⋯` of subgroups of a group `G` is central when every term is
normal in `G` and each factor `A (k + 1) / A k` lies in the center of `G ⧸ A k`; a descending chain
`G = B 0 ≥ B 1 ≥ ⋯` is central when every term is normal and each factor `B k / B (k + 1)` lies in
the center of `G ⧸ B (k + 1)`. Each condition is equivalent to a commutator containment:
`⁅⊤, A (k + 1)⁆ ≤ A k`, respectively `⁅⊤, B k⁆ ≤ B (k + 1)`, for every `k`.
-/

@[expose] public section

namespace Subgroup

open scoped commutatorElement

variable {G : Type*} [Group G]

/- The image of `H` in `G ⧸ N` is central exactly when every commutator `⁅g, h⁆` with `h ∈ H`
lies in `N`. -/
private theorem map_mk'_le_center_iff {N H : Subgroup G} [N.Normal] :
    H.map (QuotientGroup.mk' N) ≤ center (G ⧸ N) ↔ ∀ g : G, ∀ h ∈ H, ⁅g, h⁆ ∈ N := by
  constructor
  · intro hc g h hh
    have hz : QuotientGroup.mk' N h ∈ center (G ⧸ N) := hc ⟨h, hh, rfl⟩
    have hcomm : QuotientGroup.mk' N g * QuotientGroup.mk' N h =
        QuotientGroup.mk' N h * QuotientGroup.mk' N g := mem_center_iff.mp hz _
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
  · rintro hc _ ⟨h, hh, rfl⟩
    refine mem_center_iff.mpr fun y => ?_
    induction y using QuotientGroup.induction_on with
    | H g =>
      have h2 : ⁅QuotientGroup.mk' N g, QuotientGroup.mk' N h⁆ = 1 := by
        rw [← map_commutatorElement, QuotientGroup.mk'_apply]
        exact (QuotientGroup.eq_one_iff _).mpr (hc g h hh)
      exact commutatorElement_eq_one_iff_mul_comm.mp h2

/- A subgroup `N` whose commutators with all of `G` lie in a subgroup `M ≤ N` is normal. -/
private theorem normal_of_commutator_top_le {M N : Subgroup G} (h : ⁅(⊤ : Subgroup G), N⁆ ≤ M)
    (hMN : M ≤ N) : N.Normal where
  conj_mem n hn g := by
    have hc : ⁅g, n⁆ ∈ N := hMN (h (commutator_mem_commutator (mem_top g) hn))
    have : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
    rw [this]
    exact N.mul_mem hc hn

/-- **Testing a central series by commutators: the ascending case.** Let `A : ℕ → Subgroup G` be
an ascending chain (`Monotone A`) with `A 0 = ⊥`. It is central, meaning every `A k` is normal in
`G` and the image of `A (k + 1)` in `G ⧸ A k` lies in the center of `G ⧸ A k`, if and only if
`⁅⊤, A (k + 1)⁆ ≤ A k` for every `k`.

Source: [K. Conrad, *Subgroup series I* (§4, Definition 4.1 and Theorem 4.3, p. 7)]
[conrad-subgroup-series-1]. -/
theorem ascending_chain_isCentral_iff (A : ℕ → Subgroup G) (h0 : A 0 = ⊥) (hA : Monotone A) :
    (∀ k, ∃ _ : (A k).Normal,
        (A (k + 1)).map (QuotientGroup.mk' (A k)) ≤ center (G ⧸ A k)) ↔
      ∀ k, ⁅(⊤ : Subgroup G), A (k + 1)⁆ ≤ A k := by
  constructor
  · intro hc k
    obtain ⟨_, hk⟩ := hc k
    exact commutator_le.mpr fun g _ x hx => map_mk'_le_center_iff.mp hk g x hx
  · intro hc k
    have hN : (A k).Normal := by
      cases k with
      | zero => rw [h0]; infer_instance
      | succ j => exact normal_of_commutator_top_le (hc j) (hA (Nat.le_succ j))
    exact ⟨hN, map_mk'_le_center_iff.mpr fun g x hx =>
      commutator_le.mp (hc k) g (mem_top g) x hx⟩

/-- **Testing a central series by commutators: the descending case.** Let `B : ℕ → Subgroup G`
be a descending chain (`Antitone B`) with `B 0 = ⊤`. It is central, meaning every `B k` is normal
in `G` and the image of `B k` in `G ⧸ B (k + 1)` lies in the center of `G ⧸ B (k + 1)`, if and only
if `⁅⊤, B k⁆ ≤ B (k + 1)` for every `k`. The normality of `B 0 = ⊤` is automatic, so the left side
asks it only of the terms `B (k + 1)`; the hypothesis `B 0 = ⊤` is the source's and is not used in
the proof.

Source: [K. Conrad, *Subgroup series I* (§4, Definition 4.1 and Theorem 4.3, p. 7)]
[conrad-subgroup-series-1]. -/
theorem descending_chain_isCentral_iff (B : ℕ → Subgroup G) (_h0 : B 0 = ⊤) (hB : Antitone B) :
    (∀ k, ∃ _ : (B (k + 1)).Normal,
        (B k).map (QuotientGroup.mk' (B (k + 1))) ≤ center (G ⧸ B (k + 1))) ↔
      ∀ k, ⁅(⊤ : Subgroup G), B k⁆ ≤ B (k + 1) := by
  constructor
  · intro hc k
    obtain ⟨_, hk⟩ := hc k
    exact commutator_le.mpr fun g _ x hx => map_mk'_le_center_iff.mp hk g x hx
  · intro hc k
    have hN : (B (k + 1)).Normal :=
      normal_of_commutator_top_le
        ((commutator_mono le_rfl (hB (Nat.le_succ k))).trans (hc k)) le_rfl
    exact ⟨hN, map_mk'_le_center_iff.mpr fun g x hx =>
      commutator_le.mp (hc k) g (mem_top g) x hx⟩

end Subgroup
