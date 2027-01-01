/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.IntervalMinDEE

/-!
# Interval MinDEE pruning and greedy estimation

For every nonnegative initial guess, an A\* search exists after pruning. Greedy estimation
returns a global minimum in at most two searches.
-/

public section

namespace Domains.Biology.ComputationalBiology.IntervalMinDEE.ContinuousRotamerSystem

variable {n : ℕ} {Rot : Fin n → Type*} {Dih : Fin n → Type*}
  [∀ i, Fintype (Rot i)] [∀ i, Nonempty (Rot i)] (S : ContinuousRotamerSystem Rot Dih)

/-- **Interval MinDEE pruning for continuous rotamers.** Suppose each position has a finite,
nonempty set of rotamers. Let $g$ minimize the energy $E$ and $a^*$ minimize the sum $E^-$ of
the template energy and the separate internal and pairwise lower bounds. Voxel minima are
interpreted as infima. Then $E^- \le E$, and $I = E(g) - E^-(a^*)$ is nonnegative. For
$I' \ge I$, if the iMinDEE criterion holds against a distinct competitor at a position, the
rejected rotamer does not occur there in $g$.

For any guess $I_0 \ge 0$, an A\* search of the survivors exists. For every such search with
result $b$, put $I_1 = E(b) - E^-(a^*)$. If $I_1 \le I_0$, then $I \le I_0$, $g$ survives and
$b$ minimizes $E$ globally. Otherwise $I \le I_1$, a search at $I_1$ exists and every such
search returns a global minimizer of $E$. Search existence for the initial guess is derived here.

Source: [P. Gainza, K. E. Roberts and B. R. Donald, *Protein design using continuous rotamers*
(Results, Equations (6)–(8), Propositions 1 and 2)][gainza2012continuous] (not read; unverified). -/
theorem intervalMinDEE_correct {g aStar : Assignment Rot} (hg : IsMinOn S.energy Set.univ g)
    (ha : IsMinOn S.lowerEnergy Set.univ aStar) :
    (∀ a, S.lowerEnergy a ≤ S.energy a) ∧ 0 ≤ S.interval g aStar ∧
      (∀ I' ≥ S.interval g aStar, ∀ (i : Fin n) (r t : Rot i),
        r ≠ t → S.IMinDEECriterion i r t I' → g i ≠ r) ∧
      ∀ I₀ ≥ (0 : ℝ), (∃ l k b, S.IsAStarSearch I₀ l k b) ∧
        ∀ l k b, S.IsAStarSearch I₀ l k b →
          let I₁ := S.interval b aStar
          (I₁ ≤ I₀ ∧ S.interval g aStar ≤ I₀ ∧ g ∈ S.survivors I₀ ∧ IsMinOn S.energy Set.univ b) ∨
          (I₀ < I₁ ∧ S.interval g aStar ≤ I₁ ∧ (∃ l' k' c, S.IsAStarSearch I₁ l' k' c) ∧
            ∀ l' k' c, S.IsAStarSearch I₁ l' k' c → IsMinOn S.energy Set.univ c) := by
  refine ⟨S.lowerEnergy_le_energy, S.interval_nonneg ha, ?_, ?_⟩
  · intro I' hI i r t hne hcrit heq
    exact S.mem_survivors ha hI i ⟨t, heq.symm ▸ hne.symm, heq.symm ▸ hcrit⟩
  intro I₀ h₀
  -- Even an underestimate cannot eliminate a minimizer of the lower bound.
  have hs : aStar ∈ S.survivors I₀ := by
    rintro i ⟨t, -, h⟩
    exact (isMinOn_univ_iff.mp ha (Function.update aStar i t)).not_gt
      ((S.lowerEnergy_update_lt rfl h).trans_le (sub_le_self _ h₀))
  refine ⟨S.exists_isAStarSearch ⟨aStar, hs⟩, ?_⟩
  intro l k b hb
  rcases le_or_gt (S.interval b aStar) I₀ with h | h
  · exact Or.inl ⟨h, S.gem_stop hg ha (IsAStarSearch.isMinOn S hb).2 h⟩
  · obtain ⟨hI, ⟨a, ha', -⟩, hmin⟩ := S.gem_second_search hg ha b
    exact Or.inr ⟨h, hI, S.exists_isAStarSearch ⟨a, ha'⟩,
      fun _ _ c hc => hmin c (IsAStarSearch.isMinOn S hc).2⟩

end Domains.Biology.ComputationalBiology.IntervalMinDEE.ContinuousRotamerSystem
