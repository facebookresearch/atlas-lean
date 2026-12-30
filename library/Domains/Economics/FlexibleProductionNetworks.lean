/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionNetworkWithEntry
public import Mathlib.Topology.Order.Lattice

/-!
# Flexible production networks amplify gains and mitigate losses

In the production network with entry (`productionNetworkWithEntry`), GDP with a fixed operating
set is the value of the planner's problem with that set, and optimal GDP is its maximum over
operating sets. `fixedNetworkGain_le_optimalGain_and_continuousOn` shows that a change in
productivities moves optimal GDP up at least as much as it moves GDP with the operating set held
at its old optimum, and that optimal GDP is continuous when GDP with each fixed operating set is.

## References

* [M. Taschereau-Dumouchel, *Cascades and fluctuations in an economy with an endogenous production
  network*][taschereaudumouchel2026cascades] (not read; unverified)
-/

@[expose] public section

namespace Domains.Economics.FlexibleProductionNetworks

open WantedExt.Economics.ProductionNetworkWithEntryWanted

/-- **Flexible networks amplify gains and mitigate losses.** In the production network with entry,
write $C(\theta, z)$ for GDP in the efficient allocation with operating set
$\theta \in \{0, 1\}^n$ and productivities $z$, let $\theta^*(z)$ maximize $C(\cdot, z)$ over
$\{0, 1\}^n$, and let $C^*(z) = C(\theta^*(z), z)$. Then for all productivity vectors $z$ and
$z'$,

$$C^*(z') - C^*(z) \ge C(\theta^*(z), z') - C(\theta^*(z), z),$$

and if $C(\theta, \cdot)$ is continuous for every $\theta \in \{0, 1\}^n$, then $C^*$ is
continuous.

Here the model's parameters and hypotheses are those of `productionNetworkWithEntry`, whose
productivities are positive, so productivity vectors range over the positive vectors and
continuity is continuity on that set. $C(\theta, z)$ is read as the supremum of the consumption
aggregate over the feasible allocations with operating vector $\theta$ in the model with
productivities $z$, taken to be $0$ when there is no such allocation or the supremum is infinite.
Operating vectors are the vectors with entries $0$ or $1$, and $\theta^*$ is any choice of a
maximizer for each positive $z$.

Source: as stated on the repository page `flexible-networks-amplify-gains-and-mitigate-losses.md`
in the folder `production-networks-with-entry/` of
`graph/roadmap/Economics/general-equilibrium/production-networks/`, which credits
[M. Taschereau-Dumouchel, *Cascades and fluctuations in an economy with an endogenous production
network* (Section 6, Propositions 9 and 11. Pages 1380–1381.)][taschereaudumouchel2026cascades]
(not read; unverified). -/
theorem fixedNetworkGain_le_optimalGain_and_continuousOn (n : ℕ) (β : Fin n → ℝ)
    (hβ : ∀ j, 0 ≤ β j) (σ : ℝ) (hσ : 1 < σ) (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j)
    (Ω : Fin n → Fin n → ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j) (hΩpos : ∀ j, 0 < ∑ i, Ω i j)
    (ε : Fin n → ℝ) (hε : ∀ j, 1 < ε j) (α : Fin n → ℝ) (hα : ∀ j, 0 < 1 - α j ∧ 1 - α j < 1)
    (A : ℝ) (hA : 0 < A) :
    let P : Set (Fin n → ℝ) := {z | ∀ j, 0 < z j}
    let Θ : Set (Fin n → ℝ) := {θ | ∀ j, θ j = 0 ∨ θ j = 1}
    let C : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun θ z =>
      if hz : ∀ j, 0 < z j then
        sSup {y | ∃ c x l,
          (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.Feasible
            c x l θ ∧
          (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.consumption
            c = y}
      else 0
    ∀ θstar : (Fin n → ℝ) → Fin n → ℝ,
      (∀ z ∈ P, θstar z ∈ Θ ∧ ∀ θ ∈ Θ, C θ z ≤ C (θstar z) z) →
      (∀ z ∈ P, ∀ z' ∈ P, C (θstar z) z' - C (θstar z) z ≤ C (θstar z') z' - C (θstar z) z) ∧
      ((∀ θ ∈ Θ, ContinuousOn (C θ) P) → ContinuousOn (fun z => C (θstar z) z) P) := by
  intro P Θ C θstar hmax
  refine ⟨fun z hz z' hz' => ?_, fun hcont => ?_⟩
  · linarith [(hmax z' hz').2 (θstar z) (hmax z hz).1]
  -- The operating vectors are the images of the Boolean vectors, a finite nonempty set.
  set S : Finset (Fin n → ℝ) :=
    Finset.univ.image (fun b : Fin n → Bool => fun j => if b j then (1 : ℝ) else 0) with hS
  have hmem : ∀ θ, θ ∈ S ↔ θ ∈ Θ := by
    intro θ
    constructor
    · intro h
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h
      intro j
      by_cases hb : b j <;> simp [hb]
    · intro h
      refine Finset.mem_image.mpr ⟨fun j => decide (θ j = 1), Finset.mem_univ _, ?_⟩
      funext j
      rcases h j with h0 | h1
      · simp [h0]
      · simp [h1]
  have hne : S.Nonempty := Finset.univ_nonempty.image _
  -- On the positive vectors, `C (θstar z) z` is the maximum of `C θ z` over the operating vectors.
  have heq : Set.EqOn (fun z => C (θstar z) z) (fun z => S.sup' hne (fun θ => C θ z)) P := by
    intro z hz
    refine le_antisymm (Finset.le_sup' (fun θ => C θ z) ((hmem _).mpr (hmax z hz).1)) ?_
    exact Finset.sup'_le hne _ fun θ hθ => (hmax z hz).2 θ ((hmem θ).mp hθ)
  exact (ContinuousOn.finset_sup'_apply hne fun θ hθ => hcont θ ((hmem θ).mp hθ)).congr heq

end Domains.Economics.FlexibleProductionNetworks
