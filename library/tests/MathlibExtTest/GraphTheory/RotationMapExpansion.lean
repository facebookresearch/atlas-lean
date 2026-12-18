/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RotationMapExpansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for spectral expansion, stationary laws and return times

Two connected regular multigraphs on two vertices have mean-zero eigenvalues `1 / 3`
and `-1 / 3`. The tests use attainment to determine their spectral expansions and the
upper-bound conclusion to bound a concrete negative eigenvalue. A three-vertex graph
with mean-zero eigenvalues `3 / 4` and `1 / 4` tests maximality and a strict bound.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*,
Bull. Amer. Math. Soc. 43 (2006), Section 2.
-/

open scoped BigOperators
open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

namespace MathlibExtTest.GraphTheory.RotationMapExpansion

private def positivePair : RotationMap Bool (Fin 3) where
  rot p := (if p.2 = 0 then !p.1 else p.1, p.2)
  rot_rot p := by
    apply Prod.ext <;> by_cases h : p.2 = 0 <;> simp [h]

private def negativePair : RotationMap Bool (Fin 3) where
  rot p := (if p.2 = 0 then p.1 else !p.1, p.2)
  rot_rot p := by
    apply Prod.ext <;> by_cases h : p.2 = 0 <;> simp [h]

private theorem positive_walk (f : Bool → ℝ) (hm : (𝔼 v, f v) = 0) :
    positivePair.normalizedWalk f = (1 / 3 : ℝ) • f := by
  have h : f true + f false = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    simpa [Fintype.sum_bool] using
      (div_eq_zero_iff.mp hm).resolve_right (by norm_num)
  funext v
  cases v <;> norm_num [normalizedWalk, positivePair, Fin.sum_univ_succ] <;> linarith

private theorem negative_walk (f : Bool → ℝ) (hm : (𝔼 v, f v) = 0) :
    negativePair.normalizedWalk f = (-1 / 3 : ℝ) • f := by
  have h : f true + f false = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    simpa [Fintype.sum_bool] using
      (div_eq_zero_iff.mp hm).resolve_right (by norm_num)
  funext v
  cases v <;> norm_num [normalizedWalk, negativePair, Fin.sum_univ_succ] <;> linarith

private theorem expansion_of_scalar_walk (G : RotationMap Bool (Fin 3)) (c : ℝ)
    (hw : ∀ f : Bool → ℝ, (𝔼 v, f v) = 0 → G.normalizedWalk f = c • f) :
    G.walkLambda = |c| := by
  obtain ⟨t, f, hfn, hfm, hfe, ha⟩ :=
    (G.walkLambda_isGreatest_abs_eigenvalue (by decide)).1
  have htf : t • f = c • f := hfe.symm.trans (hw f hfm)
  have ht : t = c := (smul_left_injective ℝ hfn) htf
  simpa only [ht] using ha

example : positivePair.walkLambda = (1 / 3 : ℝ) := by
  simpa using expansion_of_scalar_walk positivePair (1 / 3) positive_walk

example : negativePair.walkLambda = (1 / 3 : ℝ) := by
  convert expansion_of_scalar_walk negativePair (-1 / 3) negative_walk using 1
  norm_num

private def signFunction (v : Bool) : ℝ := if v then -1 else 1

example : (1 / 3 : ℝ) ≤ negativePair.walkLambda := by
  have hn : signFunction ≠ 0 := by
    intro h
    have h' := congrFun h false
    simp [signFunction] at h'
  have hm : (𝔼 v, signFunction v) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    norm_num [Fintype.sum_bool, signFunction]
  have h := (negativePair.walkLambda_isGreatest_abs_eigenvalue (by decide)).2
    ⟨(-1 / 3 : ℝ), signFunction, hn, hm, negative_walk signFunction hm, rfl⟩
  norm_num at h
  exact h

private def lazyPath : RotationMap (Fin 3) (Fin 4) where
  rot p := (if p.2 = 0 then Equiv.swap 0 1 p.1 else
    if p.2 = 1 then Equiv.swap 1 2 p.1 else p.1, p.2)
  rot_rot p := by
    apply Prod.ext <;> by_cases h₀ : p.2 = 0 <;> by_cases h₁ : p.2 = 1 <;>
      simp [h₀, h₁]

private def largeFunction (v : Fin 3) : ℝ := if v = 0 then 1 else if v = 1 then 0 else -1

private def smallFunction (v : Fin 3) : ℝ := if v = 1 then -2 else 1

private theorem large_eigenvalue :
    largeFunction ≠ 0 ∧ (𝔼 v, largeFunction v) = 0 ∧
      lazyPath.normalizedWalk largeFunction = (3 / 4 : ℝ) • largeFunction := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrFun h 0
    norm_num [largeFunction] at h'
  · rw [Fintype.expect_eq_sum_div_card]
    norm_num [largeFunction, Fin.sum_univ_succ]
  · funext v
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) v <;>
      norm_num [normalizedWalk, lazyPath, largeFunction, Fin.sum_univ_succ,
        Equiv.swap_apply_def]

private theorem small_eigenvalue :
    smallFunction ≠ 0 ∧ (𝔼 v, smallFunction v) = 0 ∧
      lazyPath.normalizedWalk smallFunction = (1 / 4 : ℝ) • smallFunction := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrFun h 0
    norm_num [smallFunction] at h'
  · rw [Fintype.expect_eq_sum_div_card]
    norm_num [smallFunction, Fin.sum_univ_succ]
  · funext v
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) v <;>
      norm_num [normalizedWalk, lazyPath, smallFunction, Fin.sum_univ_succ,
        Equiv.swap_apply_def]

private theorem lazyPath_bound : lazyPath.IsWalkBound (3 / 4) := by
  refine ⟨by norm_num, ?_⟩
  intro f hm
  have hs : f 0 + f 1 + f 2 = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    norm_num [Fin.sum_univ_succ] at hm
    linarith
  have hw : lazyPath.normalizedWalk f = fun v =>
      if v = 0 then (3 * f 0 + f 1) / 4 else
      if v = 1 then (f 0 + 2 * f 1 + f 2) / 4 else (f 1 + 3 * f 2) / 4 := by
    funext v
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) v <;>
      norm_num [normalizedWalk, lazyPath, Fin.sum_univ_succ,
        Equiv.swap_apply_def] <;> linarith
  rw [hw, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_succ]
  have h₂ : f 2 = -(f 0 + f 1) := by linarith
  rw [h₂]
  nlinarith [sq_nonneg (f 1)]

private theorem lazyPath_expansion : lazyPath.walkLambda = (3 / 4 : ℝ) := by
  apply le_antisymm (lazyPath.walkLambda_le_of_bound lazyPath_bound)
  have h := (lazyPath.walkLambda_isGreatest_abs_eigenvalue (by decide)).2
    ⟨(3 / 4 : ℝ), largeFunction, large_eigenvalue.1, large_eigenvalue.2.1,
      large_eigenvalue.2.2, rfl⟩
  convert h using 1
  norm_num

example : lazyPath.walkLambda = (3 / 4 : ℝ) := lazyPath_expansion

example : |(1 / 4 : ℝ)| ≤ lazyPath.walkLambda ∧ |(1 / 4 : ℝ)| < lazyPath.walkLambda := by
  refine ⟨(lazyPath.walkLambda_isGreatest_abs_eigenvalue (by decide)).2
    ⟨(1 / 4 : ℝ), smallFunction, small_eigenvalue.1, small_eigenvalue.2.1,
      small_eigenvalue.2.2, rfl⟩, ?_⟩
  rw [lazyPath_expansion]
  norm_num

/-! ## First returns use positive time and count parallel labels -/

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

-- Two labels cross between 0 and 1, one label stays put. All three labels at vertex 2 loop.
private def threeWalk : RotationMap (Fin 3) (Fin 3) where
  rot z := (if z.2 = 2 then z.1 else Equiv.swap 0 1 z.1, z.2)
  rot_rot := by decide

private theorem isolated {v : Fin 3} (h : threeWalk.LabelReaches 2 v) : v = 2 := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨j, rfl⟩ := step; subst_vars
    exact (by decide : ∀ j : Fin 3, (threeWalk.rot (2, j)).1 = 2) j

private theorem pair_component (v : Fin 3) : threeWalk.LabelReaches 0 v ↔ v ≠ 2 := by
  constructor
  · rintro path rfl
    have invariant {x y : Fin 3} (h : threeWalk.LabelReaches x y) (hx : x ≠ 2) : y ≠ 2 := by
      induction h with
      | refl => exact hx
      | tail _ e ih => obtain ⟨j, rfl⟩ := e; exact (by decide : ∀ x j : Fin 3,
                          x ≠ 2 → (threeWalk.rot (x, j)).1 ≠ 2) _ j ih
    exact invariant path (by decide) rfl
  · intro hv; fin_cases v
    · exact .refl
    · exact .single ⟨0, rfl⟩
    · exact (hv rfl).elim

-- The degree is three at all vertices, but return means are the component sizes two and one.
example : (∫⁻ ω, threeWalk.positiveHit {0} 0 ω ∂labelStreamLaw (Fin 3)) = 2 ∧
    (∫⁻ ω, threeWalk.positiveHit {2} 2 ω ∂labelStreamLaw (Fin 3)) = 1 := by
  classical
  constructor
  · rw [(threeWalk.expected_first_return 0).1]
    have eq : Finset.univ.filter (fun v ↦ threeWalk.LabelReaches 0 v) =
        ({0, 1} : Finset (Fin 3)) := by
      ext v
      simp only [mem_filter, Finset.mem_univ, true_and, pair_component, mem_insert, mem_singleton]
      omega
    rw [eq]; norm_num
  · rw [(threeWalk.expected_first_return 2).1]
    have eq : Finset.univ.filter (fun v ↦ threeWalk.LabelReaches 2 v) = {2} := by
      ext v; simp only [mem_filter, Finset.mem_univ, true_and, mem_singleton]
      exact ⟨isolated, fun eq ↦ eq ▸ Relation.ReflTransGen.refl⟩
    rw [eq]; simp

-- The chance of hitting 1 from 0 on the first step is 2/3, not 1/2 from counting neighbors.
-- From the isolated vertex, even an infinite label stream never visits 1.
example :
    labelStreamLaw (Fin 3) {ω | ∃ j ≤ 1, threeWalk.labelPosition 0 ω j ∈ ({1} : Finset (Fin 3))}
        = 2 / 3 ∧
    labelStreamLaw (Fin 3)
      {ω | ∃ j, threeWalk.labelPosition 2 ω j ∈ ({1} : Finset (Fin 3))} = 0 := by
  constructor
  · rw [(threeWalk.target_visit_probability {1} 0).1 1]; norm_num [hitBy, normalizedWalk,
      Fintype.card_fin, Fin.sum_univ_three, threeWalk, Equiv.swap_apply_def,
      ENNReal.ofReal_div_of_pos]
  · rw [(threeWalk.target_visit_probability {1} 2).2]; apply ite_eq_right
    rintro ⟨v, hv, path⟩; obtain rfl := Finset.mem_singleton.mp hv
    exact (by decide : (1 : Fin 3) ≠ 2) (isolated path)

-- A disconnected stationary law can be concentrated on the singleton component.
example : let p := PMF.pure (2 : Fin 3)
    (∀ y, ∑ x, (p x).toReal * (threeWalk.adjMatrix x y / Fintype.card (Fin 3)) = (p y).toReal) ∧
      p ≠ PMF.uniformFintype (Fin 3) := by
  intro p; constructor
  · apply (threeWalk.stationary_component_iff p).1.mpr
    intro x y path
    have inv : (x = 2 ↔ y = 2) := by
      induction path with
      | refl => rfl
      | tail _ st ih =>
        obtain ⟨j, rfl⟩ := st; exact ih.trans ((by decide : ∀ x j : Fin 3,
          x = 2 ↔ (threeWalk.rot (x, j)).1 = 2) _ j)
    by_cases hx : x = 2
    · simp [p, PMF.pure_apply, hx, inv.mp hx]
    · have hy : y ≠ 2 := fun h ↦ hx (inv.mpr h)
      simp [p, PMF.pure_apply, hx, hy]
  · intro eq; have at₀ := congrArg (fun q : PMF (Fin 3) ↦ q 0) eq
    norm_num [p, PMF.pure_apply, PMF.uniformFintype_apply] at at₀
    exact (ENNReal.inv_ne_zero.mpr (by norm_num : (3 : ENNReal) ≠ ⊤)) at₀.symm

-- For targets 0 and 2, both starts survive time zero. Only the start at 0 may avoid
-- the target set on the first step, with probability 2/3. The total is 8/3.
example : let B : Finset (Fin 3) := {0, 2}
    (∑ x ∈ B, ∑ j ∈ range 2, labelStreamLaw (Fin 3)
      {ω | (j : WithTop ℕ) < hittingAfter (fun t w ↦ threeWalk.labelPosition x w t)
        (↑B : Set (Fin 3)) 1 ω}) = ENNReal.ofReal (8 / 3) := by
  intro B; rw [(threeWalk.kac_target_set B).2 1]
  congr 1
  norm_num [B, Fin.sum_univ_three, hitBy, normalizedWalk, threeWalk, Equiv.swap_apply_def]
  have count :
      (univ.filter (fun i : Fin 3 ↦ i ≠ 2 ∨ (if i = 2 then 1 else 0 : Fin 3) = 2)).card = 2 := by
    decide
  rw [count]; norm_num

-- An unreachable target gives infinite positive hitting time, not a default return at zero.
example (ω : ℕ → Fin 3) : threeWalk.positiveHit {1} 2 ω = ⊤ := by
  have stay (n : ℕ) : threeWalk.labelPosition 2 ω n = 2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [labelPosition, ih]; exact (by decide : ∀ j : Fin 3,
                     (threeWalk.rot (2, j)).1 = 2) _
  have no : hittingAfter (fun t w ↦ threeWalk.labelPosition 2 w t)
      (↑({1} : Finset (Fin 3)) : Set (Fin 3)) 1 ω = ⊤ :=
    hittingAfter_eq_top_iff.mpr (fun j _ ↦ by simp [stay])
  unfold positiveHit; rw [no]; exact ENat.toENNReal_top

private def swapGraph : RotationMap Bool Unit where
  rot p := (!p.1, p.2)
  rot_rot := by rintro ⟨b, u⟩; cases b <;> rfl

-- A fixed function takes the same value at both ends even on a deterministic periodic walk.
example (f : Bool → ℝ) (hf : swapGraph.normalizedWalk f = f) : f false = f true := by
  apply swapGraph.harmonic_constant_of_connected _ f hf
  intro x y
  cases x <;> cases y
  · exact .refl
  · exact .single ⟨(), rfl⟩
  · exact .single ⟨(), rfl⟩
  · exact .refl

-- Period two does not destroy uniqueness of the stationary law.
example (p : PMF Bool) :
    (∀ y, ∑ x, (p x).toReal * (swapGraph.adjMatrix x y / Fintype.card Unit) = (p y).toReal) ↔
      p = PMF.uniformFintype Bool := by
  apply (swapGraph.stationary_component_iff p).2
  intro x y
  cases x <;> cases y
  · exact .refl
  · exact .single ⟨(), rfl⟩
  · exact .single ⟨(), rfl⟩
  · exact .refl

-- In the deterministic two-cycle the return time is exactly two on every stream.
example (b : Bool) (ω : ℕ → Unit) : swapGraph.positiveHit {b} b ω = 2 := by
  have ht : hittingAfter (fun j w ↦ swapGraph.labelPosition b w j)
      (↑({b} : Finset Bool) : Set Bool) 1 ω = (2 : WithTop ℕ) := by
    apply le_antisymm
    · apply hittingAfter_le_of_mem (i := 2) (by decide : 1 ≤ 2)
      cases b <;> simp [labelPosition, swapGraph]
    · by_contra! lt
      have le : hittingAfter (fun j w ↦ swapGraph.labelPosition b w j)
          (↑({b} : Finset Bool) : Set Bool) 1 ω ≤ (1 : WithTop ℕ) := by
        cases h : hittingAfter (fun j w ↦ swapGraph.labelPosition b w j)
            (↑({b} : Finset Bool) : Set Bool) 1 ω using WithTop.recTopCoe with
        | top => rw [h] at lt; contradiction
        | coe v =>
          rw [h] at lt
          apply WithTop.coe_le_coe.mpr
          exact Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp lt)
      obtain ⟨t, ⟨lo, hi⟩, visit⟩ := hittingAfter_le_iff.mp le
      obtain rfl : t = 1 := by omega
      cases b <;> simp [labelPosition, swapGraph] at visit
  unfold positiveHit; rw [ht]; rfl

end MathlibExtTest.GraphTheory.RotationMapExpansion
