/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Robust envy of two bundles with normalized interval values -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BoxValuationEnvy

open Finset

/-- **Feasible value total for a bundle.** A finite bundle has one real lower bound and
one upper bound per item. A total is possible if it is the sum of item values lying in
their respective intervals. A bundle with no items has total zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, compares the values
of assigned pieces. This itemwise uncertainty model is defined here. -/
def Possible {I : Type*} [Fintype I] (l h : I → ℝ) (a : ℝ) :=
  ∃ z : I → ℝ, (∀ i, z i ∈ Set.Icc (l i) (h i)) ∧ (∑ i, z i) = a

/-- **All bundle totals in the summed interval are possible.** For a finite bundle with
nonempty closed real intervals for its individual item values, the set of possible totals
is the closed interval from the sum of the lower limits to the sum of the upper limits.
The limits can coincide and individual intervals can be singletons.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, uses piece values.
The interval realization is proved here. -/
theorem possible_iff {I : Type*} [Fintype I] (l h : I → ℝ) (ord : ∀ i, l i ≤ h i) (v : ℝ) :
    Possible l h v ↔ v ∈ Set.Icc (∑ i, l i) (∑ i, h i) := by
  constructor
  · rintro ⟨z, box, rfl⟩
    exact ⟨sum_le_sum (fun i _ => (box i).1), sum_le_sum (fun i _ => (box i).2)⟩
  · rintro ⟨low, high⟩; let L := ∑ i, l i; let H := ∑ i, h i
    change L ≤ v at low; change v ≤ H at high
    by_cases e : L=H
    · exact ⟨l, fun i => ⟨le_rfl, ord i⟩, le_antisymm low (by linarith)⟩
    · have den : 0 < H - L := sub_pos.mpr ((low.trans high).lt_of_ne e)
      let t := (v - L) / (H - L); have tn : 0 ≤ t := div_nonneg (sub_nonneg.mpr low) den.le
      have tu : t ≤ 1 := (div_le_one den).2 (by linarith)
      have id : t * (H - L) = v - L := div_mul_cancel₀ _ den.ne'
      refine ⟨fun i => l i + t * (h i - l i), ?_, ?_⟩
      · intro i; have d := sub_nonneg.mpr (ord i)
        exact ⟨by linarith [mul_nonneg tn d], by nlinarith [mul_nonneg (sub_nonneg.mpr tu) d]⟩
      · rw [sum_add_distrib,← mul_sum, sum_sub_distrib]; change L + t * (H - L) = v; linarith

/-- **Simultaneously worst own and rival bundles.** Partition finitely many items into the
agent's own bundle, a rival's bundle and a remainder. Allow independent nonempty item-value
intervals within the three bundles and require total value one. Let $A,a$ denote the upper
and lower own-bundle totals, $B,b$ those for the rival and $C,c$ those for the remainder.
Suppose the sum of the three lower totals is at most one and that of the upper totals at
least one. The greatest signed envy (rival minus own) is
$\min(B,1-a-c)-\max(a,1-B-C)$. A single admissible valuation attains both the minimal own
total and the maximal rival total. This signed bound may be negative. Robust envy tolerance
is equivalent to this bound not exceeding the tolerance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, defines an additive
envy tolerance. The worst normalized valuation and its bound are proved here. -/
theorem envelope {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (la ha : I → ℝ) (lb hb : J → ℝ) (lc hc : K → ℝ)
    (oa : ∀ i, la i ≤ ha i) (ob : ∀ j, lb j ≤ hb j) (oc : ∀ k, lc k ≤ hc k) :
    let a := ∑ i, la i; let A := ∑ i, ha i; let b := ∑ j, lb j; let B := ∑ j, hb j
    let c := ∑ k, lc k; let C := ∑ k, hc k
    a + b + c ≤ 1 → 1 ≤ A + B + C → let x := max a (1 - B - C); let y := min B (1 - a - c)
    let fit := fun u v : ℝ => Possible la ha u ∧ Possible lb hb v ∧ Possible lc hc (1 - u - v)
    fit x y ∧ IsLeast {u : ℝ | ∃ v, fit u v} x ∧ IsGreatest {v : ℝ | ∃ u, fit u v} y ∧
      IsGreatest {z : ℝ | ∃ u v, fit u v ∧ z=v - u} (y - x) ∧
      ∀ ε : ℝ, (∀ u v, fit u v → v - u ≤ ε) ↔ y - x ≤ ε := by
  intro a A b B c C low high x y fit
  have ordA : a ≤ A := sum_le_sum fun i _ => oa i
  have ordB : b ≤ B := sum_le_sum fun j _ => ob j
  have ordC : c ≤ C := sum_le_sum fun k _ => oc k
  have bounds (u v : ℝ) : fit u v ↔
      (a ≤ u ∧ u ≤ A) ∧ (b ≤ v ∧ v ≤ B) ∧ c ≤ 1 - u - v ∧ 1 - u - v ≤ C := by
    dsimp only [fit]; rw [possible_iff la ha oa, possible_iff lb hb ob, possible_iff lc hc oc]; rfl
  have feasible : fit x y := by
    apply (bounds ..).2; dsimp [x, y]; simp only [max_def, min_def]; split_ifs <;> exact
      ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have extreme (u v : ℝ) (f : fit u v) : x ≤ u ∧ v ≤ y := by
    obtain ⟨⟨h, i⟩,⟨j, k⟩, l, m⟩ := (bounds ..).1 f
    exact ⟨max_le h (by linarith), le_min k (by linarith)⟩
  have worst (u v : ℝ) (f : fit u v) : v - u ≤ y - x := by
    have e := extreme u v f; linarith [e.1, e.2]
  refine ⟨feasible, ⟨⟨y, feasible⟩, fun u ⟨v, f⟩ => (extreme u v f).1⟩,
    ⟨⟨x, feasible⟩, fun v ⟨u, f⟩ => (extreme u v f).2⟩, ⟨⟨x, y, feasible, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨u, v, h, rfl⟩; exact worst u v h
  · intro ε; exact ⟨fun all => all x y feasible, fun cap u v f => (worst u v f).trans cap⟩

end MathlibExt.GameTheory.BoxValuationEnvy
