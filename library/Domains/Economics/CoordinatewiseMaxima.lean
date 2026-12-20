/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.GameTheory.PotentialGame

@[expose] public section

/-!
# Coordinatewise maxima of a concave potential

Finitely many players choose strategies in nonempty convex sets `S i ⊆ ℝ`, and the payoffs
have an exact potential `Φ` that is concave on the product of the strategy sets and is the
restriction of a continuously differentiable function `F` on an open neighborhood. Then a
profile is a pure Nash equilibrium iff it maximizes `Φ`.

A maximizer of an exact potential is a Nash equilibrium. Conversely, at a Nash equilibrium
`x` the potential is maximal along every coordinate slice, so by the first-order optimality
criterion the derivative of `-F` at `x` is nonnegative in every coordinate direction
`(y i - x i) eᵢ`. Summing over the coordinates gives `D(-F)(x)(y - x) ≥ 0`, and the
first-order condition for the convex function `-F` yields `Φ y ≤ Φ x`.

## Main results

* `MathlibExt.GameTheory.PotentialGameWanted.isPureNash_iff_forall_potential_le`: the pure
  Nash equilibria are exactly the global maximizers of the potential.
-/

open MathlibExt.GameTheory.PotentialGame

namespace MathlibExt.GameTheory.PotentialGameWanted

section Helpers

variable {ι : Type*} [DecidableEq ι]

/-- Coercing a unilateral update of a profile of subtype strategies to real coordinates. -/
private theorem coe_update {S : ι → Set ℝ} (x : ∀ i, ↥(S i)) (i : ι) (a : ↥(S i)) :
    (fun j => ((Function.update x i a j : ↥(S j)) : ℝ)) =
      Function.update (fun j => (x j : ℝ)) i (a : ℝ) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- A unilateral update differs from the profile by a single-coordinate vector. -/
private theorem update_sub_eq_single (x : ι → ℝ) (i : ι) (t : ℝ) :
    Function.update x i t - x = Pi.single i (t - x i) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

end Helpers

/-- **Coordinatewise maxima of a concave potential.** For finitely many players with
nonempty convex real strategy sets, an exact payoff potential that is concave on the
feasible product and extends to a continuously differentiable function on an open
neighborhood has precisely its global maximizers as pure Nash equilibria.
The cost-oriented game predicates are applied to negative payoffs and negative potential;
decidable equality of players is used to express unilateral updates.

Sources: D. Monderer and L. S. Shapley, *Potential Games*, Games and Economic Behavior 14
(1996), 124–143, §2, equation (2.2) with weights one and Lemma 2.1;
S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §4.2.3, equations (4.20)–(4.21);
P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable
Minimization*, Journal of Optimization Theory and Applications 109 (2001), 475–494,
§3, equations (4)–(5) and Lemma 3.1; M. Yildiz, *Potential Games*, MIT OpenCourseWare
14.126, Spring 2024, slide 14 (point masses) and slide 5, Proposition, part 2.
The convex optimality prerequisite is
`MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_iff_forall_fderiv_nonneg`,
applied to the negative extension. -/
public theorem isPureNash_iff_forall_potential_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Set ℝ)
    (hNonempty : ∀ i, (S i).Nonempty)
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
  have _ := hNonempty
  set x' : ι → ℝ := fun i => (x i : ℝ) with hx'
  have hx'mem : x' ∈ Set.pi Set.univ S := fun i _ => (x i).2
  have hΦF : F x' = Φ x := hRestrict x
  constructor
  · intro hNash y
    have hcoord : ∀ i (a : ↥(S i)), F (Function.update x' i a) ≤ F x' := by
      intro i a
      have h1 := hNash i a
      have h2 := hExact x i a
      have h3 := hRestrict (Function.update x i a)
      rw [coe_update, ← hx'] at h3
      simp only at h1 h2
      linarith
    have hdiff : DifferentiableAt ℝ F x' :=
      (hC1.differentiableOn one_ne_zero x' (hSubset hx'mem)).differentiableAt
        (hOpen.mem_nhds (hSubset hx'mem))
    have hG : HasFDerivAt (fun z => -F z) (-fderiv ℝ F x') x' := hdiff.hasFDerivAt.neg
    have hconv : ConvexOn ℝ (Set.pi Set.univ S) (fun z => -F z) := hConcave.neg
    have hdir : ∀ i, ∀ t ∈ S i, 0 ≤ (-fderiv ℝ F x') (Function.update x' i t - x') := by
      intro i t ht
      set T : Set (ι → ℝ) :=
        Set.pi Set.univ (Function.update (fun j => ({x' j} : Set ℝ)) i (S i))
      have hTsub : T ⊆ Set.pi Set.univ S := by
        intro z hz j _
        have hzj := hz j (Set.mem_univ j)
        by_cases h : j = i
        · subst h
          simpa using hzj
        · rw [Function.update_of_ne h, Set.mem_singleton_iff] at hzj
          rw [hzj]
          exact (x j).2
      have hTconv : Convex ℝ T := by
        refine convex_pi fun j _ => ?_
        by_cases h : j = i
        · subst h
          simpa using hConvex j
        · rw [Function.update_of_ne h]
          exact convex_singleton _
      have hxT : x' ∈ T := by
        intro j _
        by_cases h : j = i
        · subst h
          rw [Function.update_self]
          exact (x j).2
        · rw [Function.update_of_ne h]
          rfl
      have huT : Function.update x' i t ∈ T := by
        intro j _
        by_cases h : j = i
        · subst h
          simpa using ht
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          rfl
      have hmin : IsMinOn (fun z => -F z) T x' := by
        intro z hz
        have hzi : z i ∈ S i := by simpa using hz i (Set.mem_univ i)
        have hzeq : z = Function.update x' i (z i) := by
          funext j
          by_cases h : j = i
          · subst h
            simp
          · rw [Function.update_of_ne h]
            have hzj := hz j (Set.mem_univ j)
            rwa [Function.update_of_ne h, Set.mem_singleton_iff] at hzj
        have hle := hcoord i ⟨z i, hzi⟩
        have hFz : F z = F (Function.update x' i (z i)) := congrArg F hzeq
        change -F x' ≤ -F z
        simp only at hle
        linarith
      exact (MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_iff_forall_fderiv_nonneg
        (hconv.subset hTsub hTconv) hxT hG).1 hmin _ huT
    set y' : ι → ℝ := fun i => (y i : ℝ)
    have hy'mem : y' ∈ Set.pi Set.univ S := fun i _ => (y i).2
    have hsum : y' - x' = ∑ i, (Function.update x' i (y' i) - x') := by
      simp_rw [update_sub_eq_single]
      exact (Finset.univ_sum_single (y' - x')).symm
    have hnonneg : 0 ≤ (-fderiv ℝ F x') (y' - x') := by
      rw [hsum, map_sum]
      exact Finset.sum_nonneg fun i _ => hdir i (y' i) (y i).2
    have hfo :=
      MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn
        hconv hx'mem hy'mem hG
    have hΦy : F y' = Φ y := hRestrict y
    linarith
  · intro h
    exact hExact.isPureNash_of_forall_le fun t => neg_le_neg (h t)

end MathlibExt.GameTheory.PotentialGameWanted
