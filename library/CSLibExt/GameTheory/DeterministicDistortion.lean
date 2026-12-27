/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Order.Group.CompleteLattice
import Mathlib.Tactic.Linarith

/-!
# Worst-case distortion of deterministic voting rules

Every deterministic rule defined for all positive election sizes has distortion at least three.
Two candidates suffice for witnesses with a genuine metric and a positive optimal social cost.
-/

namespace Cslib.GameTheory.SocialChoice

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds (three_le_distortion)

-- Add the same positive distance to every distinct pair, preserving all comparisons
-- between a voter's distances to candidates.
private noncomputable def separate {X : Type*} [DecidableEq X] (d : PseudoMetric X ℝ)
    (δ : ℝ) (hδ : 0 < δ) : PseudoMetric X ℝ where
  toFun x y := d x y + if x = y then 0 else δ
  refl' x := by simp
  symm' x y := by simp only [d.symm x y, eq_comm (a := x)]
  triangle' x y z := by
    rw [add_add_add_comm (d x y)]
    refine add_le_add (d.triangle x y z) ?_
    by_cases h : x = y
    · subst y
      simp
    · simp only [ite_eq_right h]
      split_ifs <;> linarith

-- For two voters, passing to a genuine metric only costs half the error allowance.
private theorem exists_metric {σ : Profile (Fin 2) (Fin 2)} {d : PseudoMetric (Fin 2 ⊕ Fin 2) ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : IsConsistent σ d) (hmin : 0 < ⨅ c, socialCost d c)
    {w : Fin 2} (hcost : (3 - ε / 2) * ⨅ c, socialCost d c ≤ socialCost d w) :
    ∃ d' : PseudoMetric (Fin 2 ⊕ Fin 2) ℝ, (∀ x y, x ≠ y → 0 < d' x y) ∧
      IsConsistent σ d' ∧ 0 < ⨅ c, socialCost d' c ∧
      (3 - ε) * ⨅ c, socialCost d' c ≤ socialCost d' w := by
  -- Each cost increases by 2δ, so the loss in the comparison is at most 4δ.
  let δ := ε * (⨅ c, socialCost d c) / 8
  have hδ : 0 < δ := div_pos (mul_pos hε hmin) (by norm_num)
  let d' := separate d δ hδ
  have shift (c : Fin 2) : socialCost d' c = socialCost d c + 2 * δ := by
    simp [socialCost, d', separate, Finset.sum_add_distrib]
  have shiftMin : (⨅ c, socialCost d' c) = (⨅ c, socialCost d c) + 2 * δ := by
    simp_rw [shift]
    exact (ciInf_add (Set.finite_range (socialCost d)).bddBelow _).symm
  refine ⟨d', ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [d', separate, PseudoMetric.mk_apply, ite_eq_right hxy]
    exact add_pos_of_nonneg_of_pos (d.nonneg x y) hδ
  · intro v a b hab
    apply hc v a b
    simpa [d', separate, PseudoMetric.mk_apply] using hab
  · rw [shiftMin]
    exact add_pos hmin (mul_pos (by norm_num) hδ)
  · rw [shiftMin, shift]
    have hbudget : 4 * δ = ε / 2 * (⨅ c, socialCost d c) := by unfold δ; ring
    linarith [mul_pos hε hδ]

/-- **No deterministic voting rule has metric distortion below three.**
For all positive numbers $m$ of candidates and $n$ of voters, let $f_{m,n}$ choose one candidate
from each profile of strict total rankings. Write $S_d(c)$ for the sum of distances to candidate
$c$ from all voters. A distance is consistent if each voter ranks nearer candidates higher,
with ties unrestricted. For every real $\varepsilon>0$, some positive number $n$ of voters,
profile $\sigma$ on two candidates and consistent metric $d$ on the disjoint union of voters
and candidates give $S_d(f_{2,n}(\sigma)) \ge (3-\varepsilon) \min_c S_d(c)$ with
$\min_c S_d(c)>0$. The supremum over $m,n$ of the distortions of $f_{m,n}$ is at least three.
Each distortion is the supremum, over profiles and consistent pseudometrics, of the chosen cost
divided by the minimum candidate cost, with $0/0=1$ and $x/0=+\infty$ for $x>0$.

Source: derived here from
`MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds.three_le_distortion`. -/
public theorem three_le_iSup_distortion
    (f : ∀ m n : ℕ+, Profile (Fin m) (Fin n) → Fin m) :
    (∀ ε : ℝ, 0 < ε → ∃ (n : ℕ+) (σ : Profile (Fin 2) (Fin n))
        (d : PseudoMetric (Fin n ⊕ Fin 2) ℝ), (∀ x y, x ≠ y → 0 < d x y) ∧
        IsConsistent σ d ∧ 0 < ⨅ c, socialCost d c ∧
        (3 - ε) * ⨅ c, socialCost d c ≤ socialCost d (f 2 n σ)) ∧
      3 ≤ ⨆ m, ⨆ n, distortion (f m n) := by
  have h := three_le_distortion (V := Fin 2) (C := Fin 2) (by simp) (by simp) (by simp) (f 2 2)
  refine ⟨?_, h.2.trans (le_iSup_of_le 2 (le_iSup (fun n => distortion (f 2 n)) 2))⟩
  intro ε hε
  obtain ⟨σ, d, hc, hmin, hcost⟩ := h.1 (ε / 2) (half_pos hε)
  exact ⟨2, σ, exists_metric hε hc hmin hcost⟩

end Cslib.GameTheory.SocialChoice
