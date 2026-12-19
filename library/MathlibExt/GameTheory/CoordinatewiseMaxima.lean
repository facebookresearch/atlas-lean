/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.GameTheory.PotentialGame
import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

open MathlibExt.GameTheory.PotentialGame

/-!
# Coordinatewise maxima of a concave potential

Characterizes pure Nash equilibria of a finite-player exact potential game on convex real
strategy sets as global maximizers of the potential `Φ`, assuming `Φ` is concave on the feasible
product and extends to a `C¹` function `F` on an open neighborhood `U`.

## References

* [D. Monderer and L. S. Shapley, *Potential Games* (§2, equation (2.2) with weights one and
  Lemma 2.1)][monderer1996potential] (not read; unverified): exact potential games and the
  reduction of pure Nash equilibria of `u` to those of the identical-interest potential game
  (establishing the `←` sufficiency direction).
* [M. Yildiz, *Potential Games* (slide 5, Proposition, part 2; slide 14,
  Theorem)][yildiz2024potential]: slide 5 proves the `←` sufficiency direction for global
  maximizers; slide 14 states the equivalence for correlated equilibria (hence for pure Nash
  equilibria via point masses) when `P` itself is concave and `C¹` on convex strategy sets.
* [P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*
  (§3, equations (4)–(5) and Lemma 3.1, pp. 479–480)][tseng2001block]: regularity of a
  coordinatewise minimum on an open-neighborhood smooth domain (the coordinatewise-to-joint
  step in the `→` necessity direction).
* [S. Boyd and L. Vandenberghe, *Convex Optimization* (§4.2.3, equations (4.20)–(4.21),
  p. 139)][boyd2004convex]: first-order optimality equivalence for differentiable convex
  functions (used in both the joint step and the coordinate-slice step of the `→` direction via
  `isMinOn_iff_forall_fderiv_nonneg`).
-/

namespace MathlibExt.GameTheory.PotentialGameWanted

/-- **Coordinatewise maxima of a concave potential.** For finitely many players with
nonempty convex real strategy sets, an exact payoff potential that is concave on the
feasible product and extends to a continuously differentiable function on an open
neighborhood has precisely its global maximizers as pure Nash equilibria.
The cost-oriented game predicates are applied to negative payoffs and negative potential;
decidable equality of players is used to express unilateral updates.

The hypothesis `_hNonempty : ∀ i, (S i).Nonempty` stays in the signature to match the
wanted statement and is intentionally unused in the proof because the feasible profile
`x : ∀ i, ↥(S i)` already witnesses `⟨(x i : ℝ), (x i).2⟩ ∈ S i` for every player `i`.
The convex optimality prerequisite is
`MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_iff_forall_fderiv_nonneg`, applied
to the negative extension `-F`.

Sources:
- `←` (global maximizer implies pure Nash equilibrium): [D. Monderer and L. S. Shapley,
  *Potential Games* (§2, equation (2.2) with weights one and Lemma 2.1)][monderer1996potential]
  (not read; unverified) and [M. Yildiz, *Potential Games* (slide 5, Proposition,
  part 2)][yildiz2024potential].
- `→` (pure Nash equilibrium implies global maximizer via slice and joint first-order
  optimality): [P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable
  Minimization* (§3, equations (4)–(5) and Lemma 3.1, pp. 479–480)][tseng2001block] and
  [S. Boyd and L. Vandenberghe, *Convex Optimization* (§4.2.3, equations (4.20)–(4.21),
  p. 139)][boyd2004convex].
- Correlated-equilibrium formulation (giving both directions for point masses when `Φ` itself
  is `C¹` and concave on convex strategy sets): [M. Yildiz, *Potential Games* (slide 14,
  Theorem)][yildiz2024potential]. -/
theorem isPureNash_iff_forall_potential_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Set ℝ)
    (_hNonempty : ∀ i, (S i).Nonempty)
    (hConvex : ∀ i, Convex ℝ (S i))
    (u : ι → (∀ i, ↥(S i)) → ℝ)
    (Φ : (∀ i, ↥(S i)) → ℝ)
    (F : (ι → ℝ) → ℝ)
    (U : Set (ι → ℝ))
    (hOpen : IsOpen U)
    (hSubset : Set.pi Set.univ S ⊆ U)
    (hC1 : ContDiffOn ℝ 1 F U)
    (hRestrict : ∀ x : ∀ i, ↥(S i), F (fun i => (x i : ℝ)) = Φ x)
    (hConcave : ConcaveOn ℝ (Set.pi Set.univ S) F)
    (hExact : IsExactPotential (fun i x => -u i x) (fun x => -Φ x))
    (x : ∀ i, ↥(S i)) :
    IsPureNash (fun i y => -u i y) x ↔ ∀ y : ∀ i, ↥(S i), Φ y ≤ Φ x := by
  constructor
  · intro hNash y
    let P : Set (ι → ℝ) := Set.pi Set.univ S
    let a : ι → ℝ := fun i ↦ (x i : ℝ)
    have ha : a ∈ P := fun i _ ↦ (x i).2
    have hFdiff : DifferentiableAt ℝ F a :=
      (hC1.contDiffAt (hOpen.mem_nhds (hSubset ha))).differentiableAt one_ne_zero
    let g : (ι → ℝ) → ℝ := fun z ↦ -F z
    let g' : (ι → ℝ) →L[ℝ] ℝ := -(fderiv ℝ F a)
    have hg' : HasFDerivAt g g' a := hFdiff.hasFDerivAt.neg
    have hg_conv : ConvexOn ℝ P g := hConcave.neg
    have hmin : IsMinOn g P a := by
      rw [MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_iff_forall_fderiv_nonneg
        hg_conv ha hg']
      intro z hz
      have hdecomp : z - a = ∑ i : ι, Pi.single i (z i - a i) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      -- Restrict `g` to the coordinate slice varying only coordinate `i`
      let Pᵢ : Set (ι → ℝ) := {w : ι → ℝ | w i ∈ S i ∧ ∀ j, j ≠ i → w j = a j}
      have hPᵢ_sub : Pᵢ ⊆ P := fun w hw j _ ↦ by
        by_cases hji : j = i
        · subst hji; exact hw.1
        · rw [hw.2 j hji]; exact (x j).2
      have hPᵢ_conv : Convex ℝ Pᵢ := by
        intro w₁ hw₁ w₂ hw₂ c₁ c₂ hc₁ hc₂ hc
        refine ⟨hConvex i hw₁.1 hw₂.1 hc₁ hc₂ hc, fun j hji ↦ ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2 j hji, hw₂.2 j hji]
        linear_combination a j * hc
      have haᵢ : a ∈ Pᵢ := ⟨(x i).2, fun _ _ ↦ rfl⟩
      have hminᵢ : IsMinOn g Pᵢ a := by
        intro w hw
        let x' : ∀ j, ↥(S j) := Function.update x i ⟨w i, hw.1⟩
        have hw_eq : w = fun j ↦ (x' j : ℝ) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [x']
          · simp [x', hji, hw.2 j hji, a]
        have hcost : -u i x ≤ -u i x' := hNash i ⟨w i, hw.1⟩
        have hex : -u i x' - -u i x = -Φ x' - -Φ x := hExact x i ⟨w i, hw.1⟩
        have hΦ : -Φ x ≤ -Φ x' := by linarith
        change g a ≤ g w
        simp only [g, a, hw_eq, hRestrict]
        exact hΦ
      have hg_convᵢ : ConvexOn ℝ Pᵢ g := hg_conv.subset hPᵢ_sub hPᵢ_conv
      have hderivᵢ :=
        (MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_iff_forall_fderiv_nonneg
          hg_convᵢ haᵢ hg').mp hminᵢ
      let zᵢ : ι → ℝ := Function.update a i (z i)
      have hzᵢ : zᵢ ∈ Pᵢ := ⟨by simp [zᵢ, hz i (Set.mem_univ i)], fun j hji ↦ by simp [zᵢ, hji]⟩
      have hsubᵢ : zᵢ - a = Pi.single i (z i - a i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [zᵢ]
        · simp [zᵢ, hji]
      rw [← hsubᵢ]
      exact hderivᵢ zᵢ hzᵢ
    have hy_mem : (fun i ↦ (y i : ℝ)) ∈ P := fun i _ ↦ (y i).2
    have hle : g a ≤ g (fun i ↦ (y i : ℝ)) := hmin hy_mem
    simp only [g, a, hRestrict] at hle
    linarith
  · intro hmax
    exact hExact.isPureNash_of_forall_le fun y ↦ neg_le_neg (hmax y)

end MathlibExt.GameTheory.PotentialGameWanted
